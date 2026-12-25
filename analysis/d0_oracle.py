"""Ceilings, NOT theories: fitted to model output on 512 docs, scored on the other 512."""
import json
import numpy as np
from d0_common import B, E, N, NS, P, Q, V
from fiveax import stats
fit, rep = slice(0, 512), slice(512, 1024); m = P.mean(0); d = N / np.maximum(NS, 1)[..., None] - Q[E]; out = {}
def shrink(prior):
    dd = N / np.maximum(NS, 1)[..., None] - prior; k = np.minimum(NS, 25).astype(int); w = np.zeros(26)
    for j in range(1, 26):
        z = k[fit] == j; w[j] = np.clip(((m[fit] - prior[fit]) * dd[fit]).sum(-1)[z].sum() / (dd[fit] ** 2).sum(-1)[z].sum(), 0, 1)
    return prior + w[k][..., None] * dd
q0 = np.stack([(np.sqrt(m[fit])[(E[fit] == s) & (NS[fit] == 0)]).mean(0) ** 2 for s in range(V)]); q0 /= q0.sum(-1, keepdims=True)
cands = {"bayes": B, "w(N) fitted, prior Q": shrink(Q[E]), "w(N) fitted, prior = model's N=0 output": shrink(q0[E])}
for k, t in cands.items():
    t = np.clip(t, 1e-12, None); e = stats.systematic_ci(P[:, rep], t[rep], B[rep]); by = [float(stats.systematic(P[:, rep], t[rep])[(NS[rep] >= l) & (NS[rep] <= h)].mean()) for l, h in ((0, 0), (1, 2), (3, 7), (8, 63))]
    out[k] = dict(E=e, S=float(stats.systematic(P[:, rep], t[rep]).mean()), by_N=by); print(f"{k:42s} S={out[k]['S']:.5f} E={e[0]:+.3f} [{e[1]:+.3f},{e[2]:+.3f}]  N=0,1-2,3-7,8+:", [round(b, 5) for b in by])
json.dump(out, open("results/calibration/d0-ceiling.json", "w"), indent=1)
