"""Numerical evaluation of the Lean-proved deletion bounds for the readout problem."""
from __future__ import annotations
import numpy as np
from scipy.special import softmax


def ce_grads(W: np.ndarray, Phi: np.ndarray, Y: np.ndarray) -> np.ndarray:
    return (softmax(Phi @ W.T, axis=1) - Y)[:, :, None] * Phi[:, None, :]


def removal_masked(W: np.ndarray, Phi: np.ndarray, Y: np.ndarray, d: np.ndarray, lam: float) -> float:
    """certified_removal_masked: matches the E3 trainer (normaliser fixed at n)."""
    return float(np.linalg.norm(ce_grads(W, Phi[d], Y[d]).sum(0)) / (lam * len(Phi)))


def removal_mean(W: np.ndarray, Phi: np.ndarray, Y: np.ndarray, d: np.ndarray, lam: float) -> float:
    """certified_removal_mean: mean loss over the remaining n - m examples."""
    return float(np.linalg.norm(ce_grads(W, Phi[d], Y[d]).sum(0) + len(d) * lam * W) / (lam * (len(Phi) - len(d))))


def loo_ridge(X: np.ndarray, y: np.ndarray, d: np.ndarray, lam_n: float) -> np.ndarray:
    """exact_loo_ridge: weights after deleting block d, without refitting."""
    A = X.T @ X + lam_n * np.eye(X.shape[1]); w = np.linalg.solve(A, X.T @ y); D = X[d]
    S = np.linalg.solve(A, D.T)
    return w + S @ np.linalg.solve(np.eye(len(d)) - D @ S, D @ w - y[d])
