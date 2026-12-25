"""python -m fiveax.run --config configs/<file>.yaml   Refuses a dirty tree; test-split runs need `make prereg-verify`."""
from __future__ import annotations
import argparse, json, subprocess, sys, time
from pathlib import Path
import numpy as np
import torch
import yaml
from fiveax import stats
from fiveax.data import bayes, universe
from fiveax.env import ROOT, env_info, git
from fiveax.models.attn_only import Transformer
from fiveax.train import trainer


def main(argv: list[str] | None = None) -> Path:
    ap = argparse.ArgumentParser(); ap.add_argument("--config", required=True); a = ap.parse_args(argv)
    raw = yaml.safe_load(Path(a.config).read_text()); split = raw["split"]
    if "FIVEAX_THREADS" in __import__("os").environ:   # explicit intra-op threads (recorded in env.json); results are bitwise only per thread count
        torch.set_num_threads(int(__import__("os").environ["FIVEAX_THREADS"]))
    if split not in {"calib", "test", "loo", "ladder", "dev"}:
        sys.exit(f"unknown split {split!r}")
    if git("status", "--porcelain", "--", ".", ":!results"):
        sys.exit("refusing to run: git tree is dirty")
    if split != "dev" and split != "calib" and subprocess.run(["bash", "tools/gates/prereg.sh"], cwd=ROOT).returncode:
        sys.exit("refusing to run a held-out split before pre-registration")
    u, t = universe.UniverseConfig(**raw["universe"]), trainer.TrainConfig(**raw["train"])
    out = ROOT / "results" / f"{Path(a.config).stem}-s{t.seed}-{time.strftime('%Y%m%dT%H%M%S')}"
    (out / "checkpoints").mkdir(parents=True)
    (out / "config.yaml").write_text(yaml.safe_dump(raw)); (out / "git_sha").write_text(git("rev-parse", "HEAD") + "\n")
    (out / "env.json").write_text(json.dumps(env_info() | {"started": time.time()}, indent=1))
    data, _ = universe.corpus(u, stream=raw.get("data_stream", 2)); start = time.time()
    snaps = [int(x) for x in raw.get("snapshots", [])]; conv = raw.get("converge"); hist: list[tuple[int, float]] = []
    stop = None
    if conv:
        mon, _ = universe.corpus(u, conv.get("n_monitor", 256), stream=4)   # monitoring stream: never used for scoring
        def stop(s: int, m: torch.nn.Module) -> bool:
            if s % conv["every"]:
                return False
            p = trainer.predict(m, mon); nll = float(-np.log(np.take_along_axis(p[:, :-1], mon[:, 1:, None], -1)).mean()); hist.append((s, nll))
            if conv.get("rule") == "final20":       # author round 3: |NLL(s) - NLL(0.8 s)| < tol
                if s < conv.get("min_steps", 0):
                    return False
                back = [h for h in hist if h[0] <= 0.8 * s]
                return bool(back) and abs(back[-1][1] - nll) < conv["tol"]
            back = [h for h in hist if h[0] <= s - conv["window"]]
            return bool(back) and back[-1][1] - nll < conv["tol"]
    res = trainer.train(t, data, u.vocab, delete=raw.get("delete", []), snapshot_at=snaps, stop=stop)
    torch.save(res.model.state_dict(), out / "checkpoints" / "final.pt")
    for k, v in res.snapshots.items():
        torch.save(v, out / "checkpoints" / f"step{k}.pt")
    ev, _ = universe.corpus(u, raw.get("n_eval", 256), stream=3); metrics: dict[str, object] = dict(steps=res.steps, loss=res.loss, hash=trainer.param_hash(res.model), seconds=time.time() - start, final_step=res.final_step, monitor_nll=hist)
    if not u.n_keys:
        ref = bayes.pstar(ev, universe.global_table(u), u.alpha)
        metrics["js_model_bayes"] = float(np.mean(stats.js(trainer.predict(res.model, ev), ref)))
    (out / "metrics.json").write_text(json.dumps(metrics, indent=1)); print(out)
    return out


if __name__ == "__main__":
    main()
