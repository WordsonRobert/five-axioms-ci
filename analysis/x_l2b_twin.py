"""A10 L2-B twin evaluation (L2B_DESIGN.md): build the exact-integer bounds for seed 0, validate them against exact network scores
(random stream-8 contexts, D1 adversarial contexts, per-cell hill climbing), and report coverage and the cell table.
usage: x_l2b_twin.py SEED NDOCS [hill] [r]   (r = redesign R of L2B_DESIGN addendum R)"""
import json, sys, time
import numpy as np
from x_l2_common import *
from fiveax.explain import l2b_twin as lt

seed = int(sys.argv[1]); ND = int(sys.argv[2]); HILL = "hill" in sys.argv[3:]; RD = "r" in sys.argv[3:]; SUF = "-r" if RD else ""
C = load(seed); T, K = C.T, C.K; imax = int(max(i for i in range(T) if C.clean[: i + 1].all()))
lam30 = np.ceil(np.array(json.load(open(XR / f"a8-cert{'' if seed == 0 else f'-s{seed}'}.json"))["lam"]) * 2 ** 30 + 2 ** 30 * 1e-6).astype(np.int64)
t0 = time.time(); tw = (lt.build_r if RD else lt.build)(C.w, lam30, T, imax); print("twin built", round(time.time() - t0), "s, imax", imax, flush=True)
lo, hi = lt.pair_bounds(tw); idx = lt.atom_index(tw); S = float(lt.S)
aidx = np.full((K, K, T), -1); 
for (a, b, j), n in idx.items():
    aidx[a, b, j] = n
for t in range(K):
    aidx[:, t, 0] = idx[(t, t, 0)]                     # j = 0 atom depends only on x_0


def scores(x):
    F = fwd(C, x); u2 = lnz(F["h1"], *C.w.ln[1])[0]
    return (u2 @ C.w.Wq[1]) @ (u2 @ C.w.Wk[1]).transpose(0, 2, 1) / 8 - mech_ln.scores_M(C.R, x)


def check(x):
    """returns (#pairs, #violations, max over pairs of (true - hi, lo - true)) for all i <= imax, j <= i."""
    D = scores(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); A = aidx[pv, x, np.arange(T)]
    ii, jj = np.tril_indices(imax + 1); m = ii >= 1; ii, jj = ii[m], jj[m]
    qa = A[:, ii]; ka = A[:, jj]; tv = D[:, ii, jj]
    l_, h_ = lo[qa, ka] / S, hi[qa, ka] / S
    viol = (tv > h_ + 1e-9) | (tv < l_ - 1e-9)
    return tv.size, int(viol.sum()), float(np.max(np.maximum(tv - h_, l_ - tv))), np.abs(tv), np.maximum(-l_, h_)


out = dict(seed=seed, method="R" if RD else "as-designed", imax=imax, build_seconds=time.time() - t0)
X = universe.corpus(C.u, ND, stream=8)[0][:, :T]; tot = viol = 0; worst = -1e9; tvs = []; Ds = []
for s0 in range(0, ND, 200):
    n_, v_, w_, tv, Dv = check(X[s0:s0 + 200]); tot += n_; viol += v_; worst = max(worst, w_); tvs.append(tv.ravel()); Ds.append(Dv.ravel())
tvs = np.concatenate(tvs); Ds = np.concatenate(Ds)
out["random"] = dict(n_pairs=tot, violations=viol, max_excess=worst, true_err_q=np.quantile(tvs, [.5, .9, .99, 1]).tolist(),
                     delta_q=np.quantile(Ds, [.1, .5, .9]).tolist(), frac_delta_le={str(t): float((Ds <= t).mean()) for t in (0.25, 0.5, 1, 2)})
print("random", out["random"], flush=True)
adv = np.array(json.load(open(XR / f"l2-adv-s{seed}.json"))["contexts"])
n_, v_, w_, tv, Dv = check(adv); out["adversarial"] = dict(n_pairs=n_, violations=v_, max_excess=w_, true_err_max=float(tv.max()))
print("adversarial", out["adversarial"], flush=True)
if HILL:   # hill-climb contexts to maximise (true - hi) and (lo - true) over all pairs: worst-case soundness search
    rng = np.random.default_rng(5); cur = rng.integers(0, K, (200, T))
    def sc(x):
        D = scores(x); pv = np.concatenate([x[:, :1], x[:, :-1]], 1); A = aidx[pv, x, np.arange(T)]
        ii, jj = np.tril_indices(imax + 1); m = ii >= 1; ii, jj = ii[m], jj[m]
        tv = D[:, ii, jj]; return np.max(np.maximum(tv - hi[A[:, ii], A[:, jj]] / S, lo[A[:, ii], A[:, jj]] / S - tv), 1)
    val = sc(cur)
    for r in range(40):
        prop = np.repeat(cur, 20, 0); k = rng.integers(0, T, len(prop)); prop[np.arange(len(prop)), k] = rng.integers(0, K, len(prop))
        pv_ = sc(prop).reshape(200, 20); j = pv_.argmax(1); b = pv_[np.arange(200), j]; imp = b > val
        cur[imp] = prop.reshape(200, 20, T)[np.arange(200), j][imp]; val = np.where(imp, b, val)
    out["hill"] = dict(max_excess=float(val.max()), violations=int((val > 1e-9).sum()))
    print("hill", out["hill"], flush=True)
tab = lt.cell_table(tw); valid = tab >= 0
out["cell_table_quantiles"] = np.quantile(tab[valid] / S, [.1, .5, .9]).tolist()
out["cell_frac_le"] = {str(t): float((tab[valid] / S <= t).mean()) for t in (0.5, 1, 2)}
np.save(XR / f"l2b-cells-s{seed}{SUF}.npy", tab)
json.dump(out, open(XR / f"l2b-twin-s{seed}{SUF}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ("random",)}))
