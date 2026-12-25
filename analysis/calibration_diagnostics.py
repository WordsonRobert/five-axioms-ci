"""Is R <= 1 a meaningful bar, is lambda_eff identified, are the certificates informative? Calibration runs only."""
import glob, itertools, json, sys
import numpy as np, torch, yaml
from fiveax import stats
from fiveax.data import bayes, universe
from fiveax.models.attn_only import Transformer
from fiveax.theory import certificates, features
from fiveax.theory.plateau_solver import solve
from fiveax.train import trainer

pat, lam_eff, a_eff = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); raw = yaml.safe_load(open(sorted(glob.glob(pat))[0] + "/config.yaml"))
u, t = universe.UniverseConfig(**raw["universe"]), trainer.TrainConfig(**raw["train"]); X, _ = universe.corpus(u); E, _ = universe.corpus(u, 64, stream=3); V = u.vocab
ms = []
for d in sorted(glob.glob(pat)):
    m = Transformer(V, t.d, t.layers, t.heads, u.T); m.load_state_dict(torch.load(d + "/checkpoints/final.pt")); ms.append(m)
P = np.stack([trainer.predict(m, E) for m in ms]); Q = universe.global_table(u); B = bayes.pstar(E, Q, u.alpha)
nll = lambda p, x: float(-np.log(np.take_along_axis(p[:, :-1], x[:, 1:, None], -1)).mean())
s3 = features.fit_stage(X[:2048], V, 3, lam_eff, a_eff); T3 = features.predict(s3, E, V, 3, a_eff); J = lambda a, b: float(stats.js(a, b).mean()); tr = X[:256]
pairs = float(np.mean([J(P[i], P[j]) for i, j in itertools.combinations(range(len(P)), 2)])); mean = P.mean(0)
lit = {"theory": T3, "bayes": B, "in-context unigram": (lambda c: c / c.sum(-1, keepdims=True))(np.eye(V)[E].cumsum(1) + 1)}
out = dict(nll_train=float(np.mean([nll(trainer.predict(m, tr), tr) for m in ms])), nll_eval=float(np.mean([nll(p, E) for p in P])),
           nll_bayes_train=nll(bayes.pstar(tr, Q, u.alpha), tr), nll_bayes_eval=nll(B, E), nll_theory_eval=nll(T3, E), js_seed_seed=pairs,
           R={k: float(np.mean([J(p, q) for p in P])) / pairs for k, q in lit.items()},
           R_of_seed_ensemble=float(np.mean([J(P[i], np.delete(P, i, 0).mean(0)) for i in range(len(P))])) / pairs,
           js_ensemble_to={k: J(mean, q) for k, q in lit.items()}, js_between_theory_and_bayes=J(T3, B))
X = X[:1024]; F = features.phi(X[:, :-1], V, 3, a_eff).reshape(-1, 1 + 2 * V); Y = np.eye(V)[X[:, 1:].ravel()]; n = len(F); L = u.T - 1; tight = {}
for lam in (1e-5, 1e-3, 1e-2):
    W = solve(F, Y, lam).W; rr = []
    for d in range(8):
        idx = np.arange(d * L, (d + 1) * L); w = np.full(n, 1 / n); w[idx] = 0
        rr.append(certificates.removal_masked(W, F, Y, idx, lam) / np.linalg.norm(solve(F, Y, lam, w, W, gtol=1e-10).W - W))
    tight[f"{lam:g}"] = float(np.median(rr))
out["median_bound_over_actual_deletion_change"] = tight
print(json.dumps(out, indent=1)); open(f"results/calibration/diagnostics-n{u.n_docs}.json", "w").write(json.dumps(out, indent=1))
