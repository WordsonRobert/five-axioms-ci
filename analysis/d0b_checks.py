"""D0b, noise-corrected. (1) max-prob of single seeds vs seed-mean; (2) p on the most frequent in-context successor vs p*;
(3) EXPLORATORY: does the ensemble use recency or counts from other states? OLS of residual on centred candidates."""
import json
import numpy as np
from d0_common import B, E, N, NS, P, Q, V
from fiveax import stats
m = P.mean(0); top = N.argmax(-1)[..., None]; g = lambda p: np.take_along_axis(p, top, -1)[..., 0]
rng = np.random.default_rng(0); ix = rng.integers(len(E), size=(1000, len(E))); rows = []
print("  N     maxprob single  maxprob of mean   p(top in-ctx) - p*  [95% CI: docs+seeds]  seeds>0")
for lo, hi in [(1, 1), (2, 2), (3, 4), (5, 7), (8, 12), (13, 20), (21, 63)]:
    z = (NS >= lo) & (NS <= hi); n = z.sum(1); d = (g(m) - g(B)) * z; bs = d.sum(1)[ix].sum(1) / n[ix].sum(1)
    sd = np.array([((g(p) - g(B)) * z).sum() / z.sum() for p in P]); e = d.sum() / z.sum(); h = 1.96 * (bs.var() + sd.var(ddof=1) / 5) ** .5
    r = dict(lo=lo, hi=hi, single=float((P.max(-1).mean(0) - B.max(-1))[z].mean()), of_mean=float((m.max(-1) - B.max(-1))[z].mean()), top=float(e), ci=[float(e - h), float(e + h)], pos=int((sd > 0).sum())); rows.append(r)
    print(f" {lo:2d}-{hi:2d}   {r['single']:+.4f}         {r['of_mean']:+.4f}          {e:+.4f}  [{e-h:+.4f},{e+h:+.4f}]   {r['pos']}/5")
I = np.eye(V)[E]; T = E.shape[1]; rec = np.zeros_like(N, float); prevmix = np.zeros_like(N, float); cum = np.cumsum(I, 1); uni = cum / cum.sum(-1, keepdims=True)
for t in range(1, T):
    j = np.arange(t)                                        # transition j -> j+1
    k = (E[:, :t] == E[:, t:t + 1]) * 0.9 ** (t - 1 - j); s = k.sum(1, keepdims=True); rec[:, t] = np.einsum("dj,djv->dv", k, I[:, 1:t + 1]) / np.where(s > 0, s, 1)
has = NS > 0; hh = N / np.maximum(NS, 1)[..., None]; pri = Q[E]; fits = {}
def expl(cols, name):
    A = np.stack([c.ravel() for c in cols], 1); half = np.zeros(E.shape, bool); half[:512] = True; hm = np.repeat(half.ravel(), V); y = (m - B).ravel()
    w = np.linalg.lstsq(A[hm], y[hm], rcond=None)[0]; t = np.clip(B + (A @ w).reshape(B.shape), 1e-6, None); t /= t.sum(-1, keepdims=True); e = stats.systematic_ci(P[:, 512:], t[512:], B[512:], B=500)
    fits[name] = dict(coef=w.tolist(), E=e); print(f"  {name:46s} E={e[0]:+.3f} [{e[1]:+.3f},{e[2]:+.3f}]  coef", np.round(w, 3))
nb = [has & (NS >= a) & (NS <= b) for a, b in ((1, 2), (3, 7), (8, 63))]; cnt = [(hh - pri) * z[..., None] for z in nb]; rc = [(rec - hh) * z[..., None] for z in nb]
un = [(uni - uni.mean((0, 1)))]
print("EXPLORATORY, fitted to model output on docs 0-511, scored on 512-1023"); expl(cnt, "count reweighting"); expl(cnt + rc, "+ recency (0.9 decay)"); expl(cnt + rc + un, "+ in-context unigram")
bias = [np.broadcast_to(np.eye(V)[v], B.shape) for v in range(V)]; expl(cnt + rc + un + bias, "+ constant token bias"); expl(cnt + rc + un + [I[..., [s]] * np.eye(V)[v] for s in range(V) for v in range(V)], "+ free 8x8 bigram offset")
json.dump(dict(conf=rows, exploratory=fits), open("results/calibration/d0b.json", "w"), indent=1)
