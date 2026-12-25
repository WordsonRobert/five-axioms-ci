"""Protocol check P1 and post-hoc variant V7: fit on the models' full training set. usage: d0c_full.py lin|log|logQ"""
import json, sys
import numpy as np
from scipy.special import softmax
from d0_common import B, E, P, U, V
from fiveax import stats
from fiveax.data import universe
from fiveax.data.bayes import counts
from fiveax.theory.plateau_solver import solve
kind = sys.argv[1]; AL = [float(z) for z in sys.argv[2:]]; Xf = universe.corpus(U)[0]; Qh = np.zeros((V, V)); np.add.at(Qh, (Xf[:, :-1].ravel(), Xf[:, 1:].ravel()), 1); Qh /= Qh.sum(1, keepdims=True)
def feats(x, a):
    C = counts(x, V); n = C.sum(-1, keepdims=True)
    h = C / np.maximum(n, 1) if kind == "lin" else np.log((C + a * (Qh[x] if kind == "logQ" else 1 / V)) / (n + a))
    return np.concatenate([np.ones((*x.shape, 1)), np.eye(V)[x], h], -1)
fit, rep = slice(0, 512), slice(512, 1024); Y = np.eye(V)[Xf[:, 1:].ravel()]; best = None; path = []
for a in ([0.] if kind == "lin" else AL):
    F = feats(Xf[:, :-1], a).reshape(-1, 1 + 2 * V); G = feats(E, a); W = None
    for lam in ((1e-3, 1e-4, 1e-5, 1e-6) if kind == "lin" else (1e-4, 1e-5)):
        s = solve(F, Y, lam, W0=W, gtol=1e-8); W = s.W; T = softmax(G @ W.T, -1); sf = float(stats.systematic(P[:, fit], T[fit]).mean())
        path.append(dict(alpha=a, lam=lam, S_fit=sf, resid=s.grad_norm)); best = min(best or (9, 0, 0, None), (sf, lam, a, T), key=lambda z: z[0])
sf, lam, a, T = best; S = stats.systematic_ci(P[:, rep], T[rep]); Ex = stats.systematic_ci(P[:, rep], T[rep], B[rep])
Qb = stats.systematic_ci(P[:, rep], np.clip((counts(E, V) + U.alpha * Qh[E]) / (counts(E, V).sum(-1, keepdims=True) + U.alpha), 1e-12, 1)[rep], B[rep])
json.dump(dict(kind=kind, lam=lam, alpha=a, S=S, E=Ex, E_bayes_with_training_bigrams=Qb, H2_to_bayes=float(stats.hellinger2(T, B)[rep].mean()), path=path), open(f"results/calibration/d0c-full-{kind}" + "".join(f"-a{z:g}" for z in AL) + ".json", "w"), indent=1)
print(f"{kind:5s} lam={lam:g} a={a:g} S={S[0]:.5f} E={Ex[0]:+.3f} [{Ex[1]:+.3f},{Ex[2]:+.3f}] H2(theory,bayes)={stats.hellinger2(T, B)[rep].mean():.5f} | Bayes formula with training-bigram prior: E={Qb[0]:+.3f} [{Qb[1]:+.3f},{Qb[2]:+.3f}] maxres={max(p['resid'] for p in path):.0e}", flush=True)
