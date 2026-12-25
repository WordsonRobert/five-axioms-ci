"""Statistics fixed by the runbook's specification. Vetted library implementations wherever one exists."""
from __future__ import annotations
from collections.abc import Sequence
import numpy as np
import dcor
import pandas as pd
import statsmodels.formula.api as smf
from sklearn.metrics import roc_auc_score
from statsmodels.stats.multitest import multipletests
from statsmodels.stats.proportion import proportion_confint
from statsmodels.stats.weightstats import ttost_paired


def js(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    """Jensen-Shannon divergence in nats along the last axis; zeros allowed."""
    m = (p + q) / 2
    def kl(a: np.ndarray) -> np.ndarray:
        return np.where(a > 0, a * (np.log(np.where(a > 0, a, 1)) - np.log(np.where(m > 0, m, 1))), 0).sum(-1)
    return np.maximum((kl(p) + kl(q)) / 2, 0)


def tost_paired(x: np.ndarray, y: np.ndarray, margin: float) -> float:
    if margin <= 0:
        raise ValueError("margin must be positive")
    return float(ttost_paired(np.asarray(x), np.asarray(y), -margin, margin)[0])


def energy_pvalue(x: np.ndarray, y: np.ndarray, num_resamples: int = 2000, seed: int = 0) -> float:
    x, y = (np.asarray(a, float).reshape(len(a), -1) for a in (x, y))
    return float(dcor.homogeneity.energy_test(x, y, num_resamples=num_resamples, random_state=seed).pvalue)


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    lo, hi = proportion_confint(k, n, alpha=alpha, method="beta")
    return float(lo), float(hi)


def holm(p: Sequence[float], alpha: float = 0.05) -> tuple[np.ndarray, np.ndarray]:
    r, a, *_ = multipletests(p, alpha=alpha, method="holm")
    return r, a


def auroc(y: Sequence[int], s: Sequence[float]) -> float:
    return float(roc_auc_score(y, s))


def mixed_js(df: pd.DataFrame):  # type: ignore[no-untyped-def]
    """E16: js ~ condition with crossed random intercepts for seed and doc."""
    return smf.mixedlm("js ~ C(condition)", df.assign(_one=1), groups="_one", re_formula="0",
                       vc_formula={"seed": "0 + C(seed)", "doc": "0 + C(doc)"}).fit()


def hierarchical_bootstrap(a: np.ndarray, B: int = 10_000, alpha: float = 0.05, seed: int = 0,
                           denom: np.ndarray | None = None) -> tuple[float, float, float]:
    """Percentile CI. `a[seed, doc, pos]`; resample seeds, then docs within seed, then positions within doc.

    With `denom` (same axes; its seed axis may differ in length, e.g. seed pairs) returns the CI of the ratio of means,
    which is the headline R. Numerator and denominator are resampled independently.
    """
    rng = np.random.default_rng(seed)
    def draws(x: np.ndarray) -> np.ndarray:
        S, D, T = x.shape
        if S < 2:
            raise ValueError("need at least two seeds")
        out = np.empty(B)
        for b in range(B):
            s = rng.integers(S, size=(S, 1)); d = rng.integers(D, size=(S, D))
            # Multinomial position weights: identical in law to drawing T positions with replacement.
            out[b] = (x[s, d] * rng.multinomial(T, np.full(T, 1 / T), size=(S, D))).sum() / (S * D * T)
        return out
    est, dr = float(a.mean()), draws(a)
    if denom is not None:
        est, dr = est / float(denom.mean()), dr / draws(denom)
    lo, hi = np.quantile(dr, [alpha / 2, 1 - alpha / 2])
    return est, float(lo), float(hi)


def hellinger2(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    """Squared Hellinger distance, 1 - sum sqrt(pq) = |sqrt p - sqrt q|^2 / 2, along the last axis."""
    return ((np.sqrt(p) - np.sqrt(q)) ** 2).sum(-1) / 2


def systematic(P: np.ndarray, t: np.ndarray) -> np.ndarray:
    """Per-context S(t) = mean_i H2(P_i, t) - (1/2) mean_{i != j} H2(P_i, P_j), for P[seed, ..., V].

    Unbiased for |E sqrt P - sqrt t|^2 / 2 with independent seeds; single contexts can be negative.
    Uses the identity S = |m - sqrt t|^2/2 - tr(sample cov)/(2 n), m = seed mean of sqrt P.
    """
    n = len(P)
    if n < 2:
        raise ValueError("need at least two seeds")
    R = np.sqrt(P); m = R.mean(0)
    return ((m - np.sqrt(t)) ** 2).sum(-1) / 2 - R.var(0, ddof=1).sum(-1) / (2 * n)


def systematic_ci(P: np.ndarray, t: np.ndarray, base: np.ndarray | None = None, B: int = 2000, seed: int = 0) -> tuple[float, float, float]:
    """S, or E = 1 - S(t)/S(base), with a 95% CI from doc bootstrap + delete-one-seed jackknife variances. P[seed, doc, pos, V].

    Resampling seeds with replacement would bias S: a repeated seed has distance 0 to itself.
    """
    def f(s: np.ndarray, b: np.ndarray | None) -> float:
        return float(s.mean()) if b is None else 1 - float(s.mean()) / float(b.mean())
    def parts(Q: np.ndarray) -> tuple[np.ndarray, np.ndarray | None]:
        return systematic(Q, t).mean(-1), None if base is None else systematic(Q, base).mean(-1)
    s, b = parts(P); est = f(s, b); rng = np.random.default_rng(seed); n = len(P)
    idx = rng.integers(len(s), size=(B, len(s))); vd = np.var([f(s[i], None if b is None else b[i]) for i in idx], ddof=1)
    jk = np.array([f(*parts(np.delete(P, i, 0))) for i in range(n)]); vs = (n - 1) / n * ((jk - jk.mean()) ** 2).sum()
    h = 1.96 * float(np.sqrt(vd + vs)); return est, est - h, est + h
