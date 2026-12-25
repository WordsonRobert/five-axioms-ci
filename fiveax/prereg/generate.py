"""E7: theory predictions for every held-out condition. Reads no test-condition model output (there is none).

Per condition writes predictions/<name>.npz (stage probabilities on the evaluation documents, float32, [stage, n, T, V]) and a row in
predictions/summary.json: gains, dimensionless timing ratios and JS between consecutive stages.
The population readout is fitted on the first 2048 training documents.
All architectures share one prediction: nothing in the theory distinguishes them.
"""
from __future__ import annotations
import hashlib, json, sys
from pathlib import Path
import numpy as np
import yaml
from fiveax import stats
from fiveax.data import universe
from fiveax.env import ROOT, git
from fiveax.prereg import grid
from fiveax.theory import features, timing


def predict_condition(name: str, lam: float, a: float) -> tuple[np.ndarray, dict[str, object]]:
    g = grid.load(); u, _ = grid.condition(g, name); V = u.vocab
    X, _ = universe.corpus(u, min(u.n_docs, 2048)); E, _ = universe.corpus(u, g["eval_docs"], stream=3); sol = None; probs, gains, certs = [], [], []
    for st in range(features.STAGES):
        sol = features.fit_stage(X, V, st, lam, a) if st else None
        probs.append(features.predict(sol, E, V, st, a)); certs.append(sol.cert if sol else 0.0)
        if st < features.STAGES - 1:
            gains.append(features.gain(sol, X, V, st, a))
    js = [float(stats.js(p, q).mean()) for p, q in zip(probs, probs[1:])]
    return np.stack(probs).astype(np.float32), dict(gains=gains, timing_ratios=timing.ratios(gains), ordered=all(x >= y for x, y in zip(gains, gains[1:])),
                                                    js_between_stages=js, certificates=certs)


def main() -> None:
    names = sys.argv[1:] or list(grid.load()["test"]); out = ROOT / "prereg/predictions"; out.mkdir(parents=True, exist_ok=True)
    par = yaml.safe_load((ROOT / "prereg/frozen_params.yaml").read_text())
    for n in names:
        p, row = predict_condition(n, float(par["lambda_eff"]), float(par["alpha_eff"])); np.savez_compressed(out / f"{n}.npz", probs=p)
        (out / f"{n}.json").write_text(json.dumps(row, indent=1)); print(n, json.dumps(row["timing_ratios"]))


def manifest() -> None:
    root = ROOT / "prereg"; fs = sorted(p for p in root.rglob("*") if p.is_file() and p.name != "MANIFEST.sha256")
    (root / "MANIFEST.sha256").write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n" for p in fs)); print(len(fs), "files at", git("rev-parse", "--short", "HEAD"))


if __name__ == "__main__":
    main()
