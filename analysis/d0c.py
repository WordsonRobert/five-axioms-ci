"""D0c: S for the declared variants. usage: d0c.py <dict> <pen>"""
import json, sys
import numpy as np
from scipy.special import softmax
from d0_common import B, E, NS, N, P, Q, U, V, X
from fiveax import stats
from fiveax.data.bayes import counts
from fiveax.theory.nuclear import solve_factored
from fiveax.theory.plateau_solver import solve

def feats(x, kind, a):
    C = counts(x, V); n = C.sum(-1, keepdims=True); h = C / np.maximum(n, 1)
    if kind == "ln": h = np.where(n > 0, (h - h.mean(-1, keepdims=True)) / np.sqrt(h.var(-1, keepdims=True) + 1e-5), 0)
    if kind == "log": h = np.log((C + a / V) / (n + a))
    return np.concatenate([np.ones((*x.shape, 1)), np.eye(V)[x], h], -1)

kind, pen = sys.argv[1:3]; only = [float(z) for z in sys.argv[3:]]; tag = ''.join(f'-a{z:g}' for z in only); fit, rep = slice(0, 512), slice(512, 1024); best = None; path = []
Y = np.eye(V)[X[:, 1:].ravel()]
for a in (only or [1., 2., 4., 8., 16.] if kind == "log" else [0.]):
    F = feats(X[:, :-1], kind, a).reshape(-1, 1 + 2 * V); G = feats(E, kind, a); W = None
    for lam in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
        if pen == "fro": s = solve(F, Y, lam, W0=W, gtol=1e-8); W, r = s.W, s.grad_norm
        else: W, r = solve_factored(F, Y, lam, W)
        T = softmax(G @ W.T, -1); sf = float(stats.systematic(P[:, fit], T[fit]).mean()); path.append(dict(alpha=a, lam=lam, S_fit=sf, S_rep=float(stats.systematic(P[:, rep], T[rep]).mean()), resid=r, rank=int((np.linalg.svd(W, compute_uv=False) > 1e-6).sum())))
        if best is None or sf < best[0]: best = (sf, lam, a, T)
_, lam, a, T = best; hh = N / np.maximum(NS, 1)[..., None] - Q[E]
wh = lambda q, m: float((((q - Q[E]) * hh).sum(-1) * m).sum() / ((hh * hh).sum(-1) * m).sum())
S = stats.systematic_ci(P[:, rep], T[rep]); Ex = stats.systematic_ci(P[:, rep], T[rep], B[rep])
o = dict(S_fit=best[0], dictionary=kind, penalty=pen, lam=lam, alpha=a, S=S, S_bayes=stats.systematic_ci(P[:, rep], B[rep]), E=Ex, H2_to_bayes=float(stats.hellinger2(T, B)[rep].mean()),
         w_by_N={f"{l}-{h}": [wh(T, (NS >= l) & (NS <= h)), wh(P.mean(0), (NS >= l) & (NS <= h)), wh(B, (NS >= l) & (NS <= h))] for l, h in ((1, 1), (3, 4), (8, 12), (13, 63))}, path=path)
json.dump(o, open(f"results/calibration/d0c-{kind}-{pen}{tag}.json", "w"), indent=1)
print(f"{kind:4s} {pen:3s} S_fit={best[0]:.5f} lam={lam:g} a={a:g} S={S[0]:.5f} [{S[1]:.5f},{S[2]:.5f}]  E={Ex[0]:+.3f} [{Ex[1]:+.3f},{Ex[2]:+.3f}] maxresid={max(p['resid'] for p in path):.1e}", {k: [round(z, 2) for z in v] for k, v in o["w_by_N"].items()}, flush=True)
