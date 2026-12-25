"""T4.1b closed forms (docs/T41B.md). Finite model: M tasks with P_m ~ Dir(a), a = alpha*Q; one query per task, N in-context draws.

F_mem(M) = H + lam/2 * M * kappa        (one-hot task feature, readout u_m = log P_m up to the softmax gauge)
F_icl    = H + Delta + lam/2 * c        (log sink-smoothed in-context feature, readout = identity, c = K)
Expectations are over task draws. Both are evaluated at the lam = 0 restricted minimisers (first order in lam).
"""
from __future__ import annotations
import math
import numpy as np
from scipy.special import betaln, digamma, gammaln, polygamma


def expected_entropy(a: np.ndarray) -> float:
    A = a.sum(); return float(digamma(A + 1) - (a / A * digamma(a + 1)).sum())


def bayes_loss(a: np.ndarray, N: int) -> float:
    """E[-log p_hat(y)], p_hat(y) = (n_y + a_y)/(N + A), n ~ Mult(N, P), y ~ P, P ~ Dir(a).
    Over the N+1 exchangeable draws, the count m_k of token k is Beta-binomial(N+1, a_k, A-a_k), and y is a uniformly
    chosen draw, so E log(n_y + a_y) = sum_k E[(m_k/(N+1)) log(m_k - 1 + a_k)]."""
    A = a.sum(); j = np.arange(1, N + 2); tot = 0.0
    for ak in a:
        logpmf = gammaln(N + 2) - gammaln(j + 1) - gammaln(N + 2 - j) + betaln(j + ak, N + 1 - j + A - ak) - betaln(ak, A - ak)
        tot += float((np.exp(logpmf) * j / (N + 1) * np.log(j - 1 + ak)).sum())
    return math.log(N + A) - tot


def kappa(a: np.ndarray) -> float:
    """E ||log P - mean(log P)||^2 = (1 - 1/K) sum psi'(a_k) + sum psi(a_k)^2 - (sum psi(a_k))^2 / K."""
    K = len(a); d = digamma(a); return float((1 - 1 / K) * polygamma(1, a).sum() + (d ** 2).sum() - d.sum() ** 2 / K)


def threshold(a: np.ndarray, N: int, lam: float) -> dict[str, float]:
    H = expected_entropy(a); Delta = bayes_loss(a, N) - H; k = kappa(a); c = float(len(a))
    return dict(H=H, Delta=Delta, kappa=k, c=c, Mstar=math.floor((2 * Delta / lam + c) / k), bound=(2 * Delta / lam + c) / k)
