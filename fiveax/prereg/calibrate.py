"""E6, second half: read the calibration runs, fit (lambda_eff, alpha_eff), report the seed-vs-seed spread.

python -m fiveax.prereg.calibrate results/calib-*   writes results/calibration/fit-n<docs>.json
Only calibration runs are read. The fit minimises mean JS(stage-3 theory, model) on the first half of the evaluation
documents; the reported numbers use the second half.
"""
from __future__ import annotations
import itertools, json, sys
from pathlib import Path
import numpy as np
import torch
import yaml
from fiveax import stats
from fiveax.data import bayes, universe
from fiveax.env import ROOT, git
from fiveax.models.attn_only import Transformer
from fiveax.prereg import grid
from fiveax.theory import features
from fiveax.train import trainer

LAMS = [1e-5, 1e-4, 1e-3, 1e-2]
ALPHAS = [1.0, 2.0, 4.0, 8.0, 16.0]
BURN = 0


def main() -> None:
    g = grid.load(); raw = yaml.safe_load((Path(sys.argv[1]) / "config.yaml").read_text())
    if raw["split"] != "calib":
        sys.exit("calibration may only read calib runs")
    u, t = universe.UniverseConfig(**raw["universe"]), trainer.TrainConfig(**raw["train"]); X, _ = universe.corpus(u); E, _ = universe.corpus(u, g["eval_docs"], stream=3)
    ps = []
    for d in map(Path, sys.argv[1:]):
        m = Transformer(u.vocab, t.d, t.layers, t.heads, u.T, t.mlp); m.load_state_dict(torch.load(d / "checkpoints/final.pt")); ps.append(trainer.predict(m, E))
    P = np.stack(ps); h = len(E) // 2; sub = X[:256]; table = {}
    for a in ALPHAS:
        W = None
        for lam in reversed(LAMS):
            s = features.fit_stage(sub, u.vocab, 3, lam, a, W); W = s.W; q = features.predict(s, E[:h], u.vocab, 3, a)
            table[(lam, a)] = float(stats.js(P[:, :h], q[None]).mean())
    lam, a = min(table, key=lambda k: table[k]); on_edge = lam in (LAMS[0], LAMS[-1]) or a in (ALPHAS[0], ALPHAS[-1])
    ref = bayes.pstar(E, universe.global_table(u), u.alpha); out: dict[str, object] = {}
    for st in range(features.STAGES):
        s3 = features.fit_stage(X[:2048], u.vocab, st, lam, a) if st else None
        out[f"js_stage{st}_model"] = float(stats.js(P[:, h:], features.predict(s3, E[h:], u.vocab, st, a)[None]).mean())
    pairs = np.stack([stats.js(P[i, h:], P[j, h:]) for i, j in itertools.combinations(range(len(P)), 2)])
    th = stats.js(P[:, h:], features.predict(s3, E[h:], u.vocab, 3, a)[None]); r, lo, hi = stats.hierarchical_bootstrap(th, 1000, denom=pairs)
    out |= dict(lambda_eff=lam, alpha_eff=a, fit_on_grid_edge=on_edge, js_seed_seed=float(pairs.mean()), js_seed_seed_sd_over_pairs=float(pairs.mean((1, 2)).std(ddof=1)),
                js_model_bayes=float(stats.js(P[:, h:], ref[None, h:]).mean()), R=r, R_ci=[lo, hi], n_seeds=len(P), git_sha=git("rev-parse", "HEAD"),
                fit_table={f"lam={k[0]:g},alpha={k[1]:g}": v for k, v in table.items()})
    o = ROOT / "results/calibration"; o.mkdir(parents=True, exist_ok=True); (o / f"fit-n{u.n_docs}.json").write_text(json.dumps(out, indent=1)); print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
