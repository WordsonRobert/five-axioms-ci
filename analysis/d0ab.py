"""D0a/b: where the seed-ensemble residual lives, and its sign as a function of N_c(s)."""
import json
import numpy as np
from d0_common import B, E, N, NS, P, Q, U, V, X
from fiveax import stats

S = stats.systematic(P, B); prior = Q[E]; hhat = N / np.maximum(NS, 1)[..., None]; tot = S.sum(); half = np.mean([stats.hellinger2(P[i], P[j]) for i in range(5) for j in range(i)], 0) / 2
bins = [(0, 0), (1, 1), (2, 2), (3, 4), (5, 7), (8, 12), (13, 20), (21, 63)]; out = {"S_bayes": stats.systematic_ci(P, B), "half_seed_H2": float(half.mean())}
rng = np.random.default_rng(0)
def w_hat(p, m):
    """Weight put on in-context frequencies: projection of p - Q on hhat - Q. Bayes: N/(N+alpha). Per document sums for the bootstrap."""
    d = hhat - prior; return ((p - prior) * d).sum(-1) * m, (d * d).sum(-1) * m
print("in-context count N\n  N        share_ctx  S        share_S  w_model  [95% CI]          w_bayes  ratio  seeds_over  dMaxProb"); rows = []
for lo, hi in bins:
    m = (NS >= lo) & (NS <= hi); r = dict(lo=lo, hi=hi, share_ctx=float(m.mean()), S=float(S[m].mean()), share_S=float(S[m].sum() / tot))
    if lo:
        a, b = w_hat(P.mean(0), m); ab, _ = w_hat(B, m); wb = ab.sum() / b.sum(); wm = a.sum() / b.sum()
        A, Bb = a.sum(1), b.sum(1); i = rng.integers(len(A), size=(2000, len(A))); vd = (A[i].sum(1) / Bb[i].sum(1)).var()
        ws = np.array([w_hat(p, m)[0].sum() / b.sum() for p in P]); h = 1.96 * (vd + ws.var(ddof=1) / len(ws)) ** .5
        r |= dict(w_model=wm, ci=[wm - h, wm + h], w_bayes=wb, seeds_over=int((ws > wb).sum()))
    r["d_maxprob"] = float((P.max(-1).mean(0) - B.max(-1))[m].mean()); rows.append(r)
    print(f"  {lo:2d}-{hi:2d}  {r['share_ctx']:8.3f}  {r['S']:.5f}  {r['share_S']:6.3f}" + (f"   {r['w_model']:.3f}  [{r['ci'][0]:.3f},{r['ci'][1]:.3f}]   {r['w_bayes']:.3f}  {r['w_model']/r['w_bayes']:.2f}   {r['seeds_over']}/5" if lo else " " * 47) + f"     {r['d_maxprob']:+.4f}")
out["by_N"] = rows; f = np.bincount(X.ravel(), minlength=V) / X.size; out["by_state"] = []
print("state (sorted by corpus frequency)\n  s  freq   mean N  S        share_S")
for s in np.argsort(f):
    m = E == s; out["by_state"].append(dict(s=int(s), freq=float(f[s]), meanN=float(NS[m].mean()), S=float(S[m].mean()), share_S=float(S[m].sum() / tot))); r = out["by_state"][-1]; print(f"  {s}  {r['freq']:.3f}  {r['meanN']:5.2f}  {r['S']:.5f}  {r['share_S']:.3f}")
print("S by N, controlling for state (rows N bin; columns states by freq)"); o = np.argsort(f)
for lo, hi in bins: print(f"  {lo:2d}-{hi:2d} ", " ".join(f"{S[(E == s) & (NS >= lo) & (NS <= hi)].mean():.4f}" if ((E == s) & (NS >= lo) & (NS <= hi)).sum() > 50 else "  -   " for s in o))
out["by_position"] = [dict(t=[a, b], S=float(S[:, a:b].mean())) for a, b in ((0, 1), (1, 4), (4, 8), (8, 16), (16, 32), (32, 64))]; print("position", [(r["t"], round(r["S"], 5)) for r in out["by_position"]])
d = P.mean(0) - B; out["bias_by_token"] = d.mean((0, 1)).tolist(); out["n0_bias_share"] = None
print("S_bayes", out["S_bayes"], "half seed H2", out["half_seed_H2"], "facts in centre:", U.n_keys); json.dump(out, open("results/calibration/d0ab.json", "w"), indent=1)
