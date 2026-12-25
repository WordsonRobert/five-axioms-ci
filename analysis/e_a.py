"""E-A (author round 3, step 1): decompose S(Bayes) at the centre into shared-data, under-training and residual parts.

Cells: shared data (one training set, 5 seeds) or independent data (one set per seed); step 3 000 or converged (round-3 rule).
  total          = S(shared, 3000)
  shared-data    = S(shared, 3000) - S(indep, 3000)
  under-training = S(indep, 3000)  - S(indep, converged)
  residual       = S(indep, converged)                      (architecture/optimiser bias that survives independent data and convergence)
The other order (under-training first, then shared data at convergence) is also reported, plus the interaction.
CIs: the same 1 024 stream-5 documents are used in every cell, so document resampling is paired across cells. Seed groups differ
between shared and independent cells, so the delete-one-seed jackknife variances add.
"""
import json
import numpy as np
from r3_common import bayes_for, load, preds, runs
from fiveax import stats
from fiveax.data import universe

sh, ind = runs("shared"), runs("indep"); assert len(sh) == 5 and len(ind) == 5, (len(sh), len(ind))
u = load(sh[0])[1]; E = universe.corpus(u, 1024, stream=5)[0]; B = bayes_for(u, E)
P = {("shared", "3000"): preds(sh, E, "step3000.pt"), ("shared", "conv"): preds(sh, E), ("indep", "3000"): preds(ind, E, "step3000.pt"), ("indep", "conv"): preds(ind, E)}
perdoc = {k: stats.systematic(v, B).mean(-1) for k, v in P.items()}
def jk(k):
    v = P[k]; n = len(v); j = np.array([stats.systematic(np.delete(v, i, 0), B).mean() for i in range(n)]); return (n - 1) / n * ((j - j.mean()) ** 2).sum()
J = {k: jk(k) for k in P}; rng = np.random.default_rng(0); idx = rng.integers(len(E), size=(10000, len(E)))
def est(w):   # w: dict cell -> coefficient
    x = sum(c * perdoc[k] for k, c in w.items()); e = float(x.mean()); vd = x[idx].mean(1).var(ddof=1); vs = sum(c * c * J[k] for k, c in w.items())
    h = 1.96 * float(np.sqrt(vd + vs)); return [e, e - h, e + h]
S3, Sc, I3, Ic = ("shared", "3000"), ("shared", "conv"), ("indep", "3000"), ("indep", "conv")
out = {"cells": {f"{a}/{b}": est({(a, b): 1}) for a, b in P},
       "order A (shared data first)": {"total": est({S3: 1}), "shared_data": est({S3: 1, I3: -1}), "under_training": est({I3: 1, Ic: -1}), "residual": est({Ic: 1})},
       "order B (under-training first)": {"under_training": est({S3: 1, Sc: -1}), "shared_data": est({Sc: 1, Ic: -1}), "residual": est({Ic: 1})},
       "interaction": est({S3: 1, I3: -1, Sc: -1, Ic: 1}),
       "half_seed_H2": {f"{a}/{b}": float(np.mean([stats.hellinger2(v[i], v[j]).mean() for i in range(5) for j in range(i)]) / 2) for (a, b), v in P.items()},
       "final_steps": {"shared": [json.load(open(d + "/metrics.json"))["final_step"] for d in sh], "indep": [json.load(open(d + "/metrics.json"))["final_step"] for d in ind]},
       "nll_eval": {f"{a}/{b}": float(-np.log(np.take_along_axis(v[:, :, :-1], E[None, :, 1:, None], -1)).mean()) for (a, b), v in P.items()},
       "nll_bayes": float(-np.log(np.take_along_axis(B[:, :-1], E[:, 1:, None], -1)).mean()),
       "runs": sh + ind}
json.dump(out, open("results/calibration/e_a_decomposition.json", "w"), indent=1)
for k, v in out.items():
    if k != "runs": print(k, json.dumps(v))
