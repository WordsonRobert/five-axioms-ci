"""E-D: LOO pilot on the development split (α=6). 10 docs × 5 seeds, masked deletion, fixed steps = base final step (CRN; bitwise check passed).
Network effect: Δ_net(d) = mean NLL on doc d's own tokens, after deleting d, minus before (self-influence).
Readout prediction: the V7 readout (λ, c from E-B) fitted on the run's own 16 384 training documents, refitted with doc d masked (weights 0,
normaliser 1/n as trainer E3); Δ_th(d) is the same quantity for the readout. Masked certificate (T2.4 certified_removal_masked):
‖W − W′‖ ≤ ‖Σ_{i∈d} ceGrad W‖/(λn); interval on each token's logit change: ±‖φ‖·bound. H4 statistics: fiveax.stats.plan.h4_loo.
usage: e_d.py -> results/calibration/e_d.json"""
import glob, json, re
import numpy as np, yaml
from scipy.special import log_softmax
from e_b import feats
from r3_common import RUNS, load, runs
from fiveax.data import universe
from fiveax.stats import plan
from fiveax.theory.plateau_solver import solve
from fiveax.train import trainer


def self_nll_net(d: str, x: np.ndarray) -> float:
    p = trainer.predict(load(d)[0], x[None])[0]
    return float(-np.log(p[np.arange(len(x) - 1), x[1:]]).mean())


if __name__ == "__main__":
    b7 = json.load(open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_b-fit-V7.json"))["best"]; lam, c = b7["lam"], b7["c"]
    rows = []
    for base in runs("dev"):
        cfg = yaml.safe_load(open(base + "/config.yaml")); s = cfg["train"]["seed"]; u = universe.UniverseConfig(**cfg["universe"])
        dels = sorted(glob.glob(f"{RUNS}/loo-s{s}-d*-s{s}-*/metrics.json"))
        if not dels:
            continue
        X = universe.corpus(u, u.n_docs, stream=cfg.get("data_stream", 2))[0]; V = u.vocab; n, T = X.shape
        Qh = np.zeros((V, V)); np.add.at(Qh, (X[:, :-1].ravel(), X[:, 1:].ravel()), 1); Qh /= Qh.sum(1, keepdims=True)
        F = feats(X[:, :-1], V, "V7", c, 1.0, Qh).reshape(-1, 1 + 2 * V); Y = np.eye(V)[X[:, 1:].ravel()]
        w = np.full(len(F), 1 / len(F)); full = solve(F, Y, lam, w=w, gtol=1e-9)
        for m in dels:
            d = m.rsplit("/", 1)[0]; doc = int(re.search(r"loo-s\d+-d(\d+)-", d)[1]); rws = slice(doc * (T - 1), (doc + 1) * (T - 1))
            wd = w.copy(); wd[rws] = 0; part = solve(F, Y, lam, w=wd, W0=full.W, gtol=1e-9)
            nll = lambda W: float(-(log_softmax(F[rws] @ W.T, 1) * Y[rws]).sum(1).mean())
            P = np.exp(log_softmax(F[rws] @ full.W.T, 1)); g = ((P - Y[rws]).T @ F[rws])                 # Σ_{i∈d} ceGrad, [V, P]
            bound = float(np.linalg.norm(g) / (lam * len(F)))
            dlog = F[rws] @ (part.W - full.W).T; phin = np.linalg.norm(F[rws], axis=1)
            rows.append(dict(seed=s, doc=doc, d_net=self_nll_net(d, X[doc]) - self_nll_net(base, X[doc]), d_th=nll(part.W) - nll(full.W),
                             cert=bound, w_change=float(np.linalg.norm(part.W - full.W)),
                             covered=bool((np.abs(dlog) <= phin[:, None] * bound + 1e-12).all()),
                             tight=float(np.median((phin * bound) / np.maximum(np.abs(dlog).max(1), 1e-15))),
                             grad_full=full.grad_norm, grad_del=part.grad_norm))
            print(rows[-1])
    x = [r["d_th"] for r in rows]; y = [r["d_net"] for r in rows]
    out = dict(rows=rows, lam=lam, c=c, h4=plan.h4_loo(x, y), n=len(rows),
               cert_coverage=sum(r["covered"] for r in rows), tightness_median=float(np.median([r["tight"] for r in rows])),
               net_mean=float(np.mean(y)), th_mean=float(np.mean(x)))
    print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=1)); json.dump(out, open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_d.json", "w"), indent=1)
