"""Every test in prereg/PLAN.md (convergence plan), as functions returning a p-value for the Holm family plus the decision inputs.
Golden values: tests/unit/test_plan_stats.py. Dry run: analysis/e_f.py (labelled DRY RUN, never a result)."""
from __future__ import annotations

from typing import Any, Sequence

import numpy as np
from scipy import stats as st

from fiveax.stats import energy_pvalue, hellinger2, holm, systematic


def _ci_p(mean: float, lo: float, hi: float, bound: float) -> float:
    """One-sided p for H0: value ≥ bound, from a 95% CI via the normal approximation (AGENT-DECIDED)."""
    se = max((hi - lo) / (2 * 1.959963984540054), 1e-300)
    return float(st.norm.sf((bound - mean) / se))


def seed_noise(P: np.ndarray) -> float:
    """½ E H²(seed_a, seed_b) over all seed pairs and documents."""
    S = P.shape[0]
    return float(np.mean([0.5 * hellinger2(P[a], P[b]).mean() for a in range(S) for b in range(a + 1, S)]))


def h_bayes_margin(P: np.ndarray, B: np.ndarray, m_bayes: float, n_boot: int = 10_000, seed: int = 0) -> dict[str, Any]:
    """H1–H3: S(Bayes)/seed-noise < m_bayes. Ratio CI: document bootstrap (seeds never resampled)."""
    S, n = P.shape[0], P.shape[1]
    s = systematic(P, B).reshape(n, -1).mean(1)                                                       # per document
    pair = np.mean([0.5 * hellinger2(P[a], P[b]) for a in range(S) for b in range(a + 1, S)], 0).reshape(n, -1).mean(1)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, n, size=(n_boot, n))
    r = s[idx].mean(1) / pair[idx].mean(1)
    mean = float(s.mean() / pair.mean()); lo, hi = (float(v) for v in np.quantile(r, [0.025, 0.975]))
    return dict(ratio=mean, ci=(lo, hi), m_bayes=m_bayes, p=float(((r >= m_bayes).sum() + 1) / (len(r) + 1)), pass_=hi < m_bayes)


def h4_loo(pred: Sequence[float], obs: Sequence[float], n_boot: int = 10_000, seed: int = 0) -> dict[str, Any]:
    """H4: Spearman ρ > 0 (one-sided) and the calibration slope (obs on pred, OLS) has a 95% bootstrap CI containing 1."""
    x, y = np.asarray(pred, float), np.asarray(obs, float)
    rho, p = st.spearmanr(x, y, alternative="greater")
    slope = float(np.polyfit(x, y, 1)[0]); rng = np.random.default_rng(seed); n = len(x); bs = []
    for _ in range(n_boot):
        i = rng.integers(0, n, n)
        if np.ptp(x[i]) > 0:
            bs.append(np.polyfit(x[i], y[i], 1)[0])
    lo, hi = (float(v) for v in np.quantile(bs, [0.025, 0.975]))
    return dict(rho=float(rho), p=float(p), slope=slope, slope_ci=(lo, hi), slope_ok=lo <= 1 <= hi)


def coverage(lo: Sequence[float], hi: Sequence[float], obs: Sequence[float]) -> dict[str, Any]:
    """Secondary: certified-interval coverage (Clopper–Pearson) and tightness = width / |observed|."""
    from fiveax.stats import clopper_pearson
    lo_, hi_, o = (np.asarray(v, float) for v in (lo, hi, obs))
    k = int(((o >= lo_) & (o <= hi_)).sum()); n = len(o)
    tight = (hi_ - lo_) / np.maximum(np.abs(o), 1e-12)
    return dict(covered=k, n=n, cp95=clopper_pearson(k, n), tightness_median=float(np.median(tight)))


def h_slope(x: Sequence[float], y: Sequence[float], sign: int, n_boot: int = 10_000, seed: int = 0) -> dict[str, Any]:
    """H5–H8: OLS slope of y on x; bootstrap over units (runs); passes if the 95% CI excludes 0 on the predicted side."""
    x_, y_ = np.asarray(x, float), np.asarray(y, float); n = len(x_); rng = np.random.default_rng(seed); bs = []
    for _ in range(n_boot):
        i = rng.integers(0, n, n)
        if np.ptp(x_[i]) > 0:
            bs.append(np.polyfit(x_[i], y_[i], 1)[0])
    bs_ = np.asarray(bs) * sign; slope = float(np.polyfit(x_, y_, 1)[0])
    lo, hi = (float(v) for v in np.quantile(np.asarray(bs), [0.025, 0.975]))
    return dict(slope=slope, ci=(lo, hi), p=float(((bs_ <= 0).sum() + 1) / (len(bs_) + 1)), pass_=(lo > 0) if sign > 0 else (hi < 0))


def ratio_error(t1: Sequence[float], t2: Sequence[float], g1: float, g2: float) -> dict[str, Any]:
    """H5–H8 secondary: observed t2/t1 and (t2-t1)/t1 vs T3.5's limits g1/g2 and g1/g2 - 1."""
    a, b = np.asarray(t1, float), np.asarray(t2, float)
    return dict(ratio=float(np.mean(b / a)), pred=g1 / g2, err=float(np.mean(b / a) - g1 / g2),
                gap=float(np.mean((b - a) / a)), gap_pred=g1 / g2 - 1)


def h9_sign(k: int, n: int) -> dict[str, Any]:
    """H9: one-sided sign test that predicted reversals occur in more than half of the runs."""
    return dict(k=k, n=n, p=float(st.binomtest(k, n, 0.5, alternative="greater").pvalue))


def h12_energy(x: np.ndarray, y: np.ndarray, num_resamples: int = 2000, seed: int = 0) -> dict[str, Any]:
    """H12 (outside Holm): energy-distance test; a small p rejects equality of the distributions."""
    return dict(p=energy_pvalue(x, y, num_resamples, seed))


def family(ps: dict[str, float], alpha: float = 0.05) -> dict[str, dict[str, Any]]:
    """Holm over the registered family (H1–H9)."""
    keys = list(ps); rej, adj = holm([ps[k] for k in keys], alpha)
    return {k: dict(p=ps[k], p_holm=float(a), reject=bool(r)) for k, r, a in zip(keys, rej, adj)}
