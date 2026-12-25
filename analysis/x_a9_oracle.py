"""A9 X8 reference: true-error coverage of clean pairs and per-cell maximum observed error (a lower bound on any sound epsHat for that cell)."""
import json, sys
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import eps_cell as ec, mech_ln
from fiveax.models.attn_only import Transformer
ROOT = Path(__file__).resolve().parents[1]; seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0; ND = 100_000
dd = ROOT / f"explain/checkpoints/a0-s{seed}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval(); T = u.T - 1
lam = np.minimum(np.array(json.load(open(ROOT / f"results/explain/a8-cert{'' if seed == 0 else f'-s{seed}'}.json"))["lam"]), 1.0)
late = set(json.load(open(ROOT / f"results/explain/e5-a0-s{seed}.json"))["late_positions"])
w = mech_ln.weights(m); R = mech_ln.readoff(m, T); X = universe.corpus(u, ND, stream=6)[0][:, :T]
cmax = np.zeros((5, 2, 5)); ccount = np.zeros((5, 2, 5), np.int64); pmax = np.zeros((5, 2, 5)); pcount = np.zeros((5, 2, 5), np.int64); n_clean = 0; le = {0.25: 0, 0.5: 0, 1.0: 0}
for s0 in range(0, ND, 5000):
    x = X[s0:s0 + 5000]; err = np.abs(mech_ln.net_forward(m, x)[0] - mech_ln.mech_logits(w, R, x)).max(-1)
    N, Lm, Lp = ec.phi(x, lam); rg = ec.regime_idx(N); bk = ec.bucket_idx(Lm); cl = np.isin(np.arange(T), list(late)).astype(int)[None].repeat(len(x), 0)
    np.maximum.at(cmax, (rg, cl, bk), err); np.add.at(ccount, (rg, cl, bk), 1)
    bp = ec.bucket_idx(Lp); np.maximum.at(pmax, (rg, cl, bp), err); np.add.at(pcount, (rg, cl, bp), 1)
    e = err[cl == 0]; n_clean += e.size
    for t in le:
        le[t] += int((e <= t).sum())
# share of clean pairs in cells whose observed max already exceeds 0.5 (no sound table can cover them)
share_bad = float(ccount[:, 0][cmax[:, 0] > 0.5].sum() / ccount[:, 0].sum())
share_bad_p = float(pcount[:, 0][pmax[:, 0] > 0.5].sum() / pcount[:, 0].sum())
out = dict(phip_clean_share_in_cells_with_obs_max_gt_0_5=share_bad_p, phip_cell_max=pmax.tolist(), seed=seed, ndocs=ND, true_cov_clean={str(k): v / n_clean for k, v in le.items()}, cell_max=cmax.tolist(), cell_count=ccount.tolist(),
           clean_share_in_cells_with_obs_max_gt_0_5=share_bad)
json.dump(out, open(ROOT / f"results/explain/a9-oracle-s{seed}.json", "w"), indent=1)
print("phi-prime share", round(share_bad_p, 3)); print(out["true_cov_clean"], "share of clean pairs in cells with observed max > 0.5:", round(share_bad, 3))
print("clean cell max [regime x bucket]:\n", np.round(cmax[:, 0], 2)); print("clean counts:\n", ccount[:, 0])
