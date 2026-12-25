"""E-B: V8/V9 (author round 3). Fit lambda, c (, gamma) on the centre (registration protocol); score E on the dev split (alpha = 6).
usage: e_b.py fit V8|V9|V7   -> results/calibration/e_b-fit-<V>.json
       e_b.py score           -> results/calibration/e_b-dev.json
"""
import json, sys
import numpy as np
from scipy.special import softmax
from r3_common import bayes_for, load, preds, runs
from fiveax import stats
from fiveax.data import universe
from fiveax.data.bayes import counts
from fiveax.theory.plateau_solver import solve

LAMS = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6]; CS = [1., 2., 4., 8., 16.]; GS = [0.8, 0.9, 0.95, 0.98, 0.99]


def rec_counts(x: np.ndarray, V: int, gam: float) -> np.ndarray:
    """[n, T, V]: recency-weighted counts of transitions out of the current token x_t, over transitions ending at or before t."""
    n, T = x.shape; M = np.zeros((n, V, V)); out = np.zeros((n, T, V)); r = np.arange(n)
    for t in range(T):
        if t:
            M *= gam; M[r, x[:, t - 1], x[:, t]] += 1
        out[:, t] = M[r, x[:, t]]
    return out


def feats(x: np.ndarray, V: int, variant: str, c: float, gam: float, Qh: np.ndarray) -> np.ndarray:
    C = rec_counts(x, V, gam) if variant == "V9" else counts(x, V)
    f = (C + c * Qh[x]) / (C.sum(-1, keepdims=True) + c)
    if variant == "V7":
        f = np.log(f)
    return np.concatenate([np.ones((*x.shape, 1)), np.eye(V)[x], f], -1)


def theory(u, variant, lam, c, gam, E, W0=None):
    X = universe.corpus(u, 2048)[0]; V = u.vocab; Qh = np.zeros((V, V)); np.add.at(Qh, (X[:, :-1].ravel(), X[:, 1:].ravel()), 1); Qh /= Qh.sum(1, keepdims=True)
    F = feats(X[:, :-1], V, variant, c, gam, Qh).reshape(-1, 1 + 2 * V); s = solve(F, np.eye(V)[X[:, 1:].ravel()], lam, W0=W0, gtol=1e-8)
    return softmax(feats(E, V, variant, c, gam, Qh) @ s.W.T, -1), s


if __name__ != "__main__":
    pass
elif sys.argv[1] == "fit":
    v = sys.argv[2]; ds = runs("indep"); u = load(ds[0])[1]; E = universe.corpus(u, 512, stream=5)[0]; P = preds(ds, E); path = []
    for gam in (GS if v == "V9" else [1.0]):
        for c in CS:
            W = None
            for lam in LAMS:
                T, s = theory(u, v, lam, c, gam, E, W); W = s.W
                path.append(dict(lam=lam, c=c, gamma=gam, S=float(stats.systematic(P, T).mean()), resid=s.grad_norm))
    best = min(path, key=lambda p: p["S"]); S_b = float(stats.systematic(P, bayes_for(u, E)).mean())
    json.dump(dict(variant=v, best=best, S_bayes_fit=S_b, E_fit_in_sample=1 - best["S"] / S_b, path=path), open(f"results/calibration/e_b-fit-{v}.json", "w"), indent=1)
    print(v, best, "in-sample E", 1 - best["S"] / S_b, "max resid", max(p["resid"] for p in path))
else:
    ds = runs("dev"); u = load(ds[0])[1]; E = universe.corpus(u, 1024, stream=5)[0]; P = preds(ds, E); B = bayes_for(u, E); out = {"dev_runs": ds, "S_bayes": stats.systematic_ci(P, B, B=10000)}
    for v in ("V8", "V9", "V7"):
        b = json.load(open(f"results/calibration/e_b-fit-{v}.json"))["best"]; T, s = theory(u, v, b["lam"], b["c"], b["gamma"], E)
        out[v] = dict(params=b, S=stats.systematic_ci(P, T, B=10000), E=stats.systematic_ci(P, T, B, B=10000), H2_to_bayes=float(stats.hellinger2(T, B).mean()), resid=s.grad_norm)
        print(v, json.dumps(out[v]))
    print("S_bayes", out["S_bayes"]); json.dump(out, open("results/calibration/e_b-dev.json", "w"), indent=1)
