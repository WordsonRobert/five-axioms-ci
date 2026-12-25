"""FC4 (explain/FC_PLAN.md §4; categories declared in state/DECISIONS.md "FC4 mass-accounting categories"): mass accounting
of the network's layer-2 attention on the DIAGNOSTICS stream (8). For query i and key j <= i, the first category that
applies: sink (j = 0), matched (x_{j-1} = x_i), leak (j >= 2, x_{j-2} = x_i), partial (x_j = x_i), other.
Acceptance: every row's category masses sum to 1 within 1e-12.
usage: fc4_mass.py SEED [NDOCS=10000]   -> results/explain/fc4-mass-s{SEED}.json"""
import json, sys
import numpy as np
from x_l2_common import XR, batched, fwd, load, matched, universe

CATS = ["sink", "matched", "leak", "partial", "other"]


def categories(x):
    """cat[n, i, j] in 0..4 (CATS order) for j <= i; -1 above the diagonal."""
    n, T = x.shape
    tri = np.tril(np.ones((T, T), bool))[None]
    mt = matched(x)
    p2 = np.concatenate([x[:, :2], x[:, :-2]], 1)                     # x_{j-2} (unused for j < 2)
    lk = (p2[:, None, :] == x[:, :, None]); lk[:, :, :2] = False
    pa = (x[:, None, :] == x[:, :, None]); pa[:, :, 0] = False
    cat = np.full((n, T, T), 4)
    cat = np.where(pa, 3, cat); cat = np.where(lk, 2, cat); cat = np.where(mt, 1, cat); cat[:, :, 0] = 0
    return np.where(tri, cat, -1)


def masses(C, x):
    a2 = fwd(C, x)["a2"]; cat = categories(x)
    return dict(m=np.stack([np.where(cat == k, a2, 0.0).sum(-1) for k in range(len(CATS))], -1), N=matched(x).sum(-1))


def main() -> None:
    seed = int(sys.argv[1]); ND = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000
    C = load(seed); T = C.T
    X = universe.corpus(C.u, ND, stream=8)[0][:, :T]
    R = batched(lambda xb: masses(C, xb), X, 250)
    M, N = R["m"], R["N"]                                              # [n, T, 5], [n, T]
    dev = np.abs(M.sum(-1) - 1.0)
    late = np.array(C.late); pos = np.arange(T)
    clean = ~np.isin(pos, late)
    cls = {"clean_1_30": clean & (pos >= 1) & (pos <= 30), "clean_1_56": clean & (pos >= 1) & (pos <= 56),
           "clean_gt56": clean & (pos > 56), "late": ~clean & (pos >= 1), "all_1_62": pos >= 1}

    def summ(mask):
        mm = np.broadcast_to(mask, M.shape[:2]) if mask.ndim == 1 else mask
        v = M[mm]
        if v.size == 0:
            return dict(n=0)
        return dict(n=int(v.shape[0]), mean={c: float(v[:, k].mean()) for k, c in enumerate(CATS)},
                    q50={c: float(np.quantile(v[:, k], 0.5)) for k, c in enumerate(CATS)},
                    q90={c: float(np.quantile(v[:, k], 0.9)) for k, c in enumerate(CATS)})

    out = dict(seed=seed, stream=8, ndocs=ND, categories=CATS, late_positions=[int(v) for v in late],
               max_row_dev=float(dev[:, 1:].max()), rows_checked=int(dev[:, 1:].size), accept=bool(dev[:, 1:].max() <= 1e-12),
               by_class={k: summ(v) for k, v in cls.items()},
               by_regime_clean_1_56={r: summ(cls["clean_1_56"][None, :] & sel)
                                     for r, sel in (("N0", N == 0), ("N1", N == 1), ("N2plus", N >= 2))},
               by_position={c: [float(M[:, i, k].mean()) for i in range(T)] for k, c in enumerate(CATS)})
    (XR / f"fc4-mass-s{seed}.json").write_text(json.dumps(out, indent=1))
    print(f"seed {seed}: max row deviation {out['max_row_dev']:.3e} accept={out['accept']}")
    for k in ("clean_1_30", "clean_1_56", "late"):
        print(" ", k, {c: round(v, 4) for c, v in out["by_class"][k].get("mean", {}).items()})


if __name__ == "__main__":
    main()
