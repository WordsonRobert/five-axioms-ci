"""Closed-form Bayes predictor pstar = (N_c(s,y) + alpha Q(s,y)) / (N_c(s) + alpha). Fact-free documents."""
from __future__ import annotations
import numpy as np


def counts(x: np.ndarray, K: int) -> np.ndarray:
    """N[t, y]: transitions s->y seen in x[:t+1], where s = x[t]. Shape [n, T, K]."""
    n, T = x.shape; C = np.zeros((n, K, K)); out = np.empty((n, T, K)); r = np.arange(n)
    for t in range(T):
        if t:
            C[r, x[:, t - 1], x[:, t]] += 1
        out[:, t] = C[r, x[:, t]]
    return out


def pstar(x: np.ndarray, Q: np.ndarray, alpha: float) -> np.ndarray:
    N = counts(x, len(Q))
    return (N + alpha * Q[x]) / (N.sum(-1, keepdims=True) + alpha)
