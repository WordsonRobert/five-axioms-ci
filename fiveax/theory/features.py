"""Plateau dictionaries Phi_k, and the theory's stage-k prediction.

stage 0: nothing (uniform)      1: bias (unigram)      2: + last token (bigram; also carries fact keys)
stage 3: + log sinkSmooth       log[(N_c(s,y) + a/V) / (N_c(s) + a)],  a = alpha_eff
Stage 3 uses the LOG of the smoothed counts: the raw probability cannot represent the Bayes predictor
(Lean: prob_feature_not_representable; amendment 2, pending sign-off).
"""
from __future__ import annotations
import numpy as np
from scipy.special import softmax
from fiveax.data.bayes import counts
from fiveax.theory.plateau_solver import Solution, solve

STAGES = 4


def phi(x: np.ndarray, V: int, stage: int, alpha_eff: float) -> np.ndarray:
    """[n, T, P_stage] features of every prefix of x."""
    n, T = x.shape; f = [np.ones((n, T, 1))]
    if stage >= 2:
        f.append(np.eye(V)[x])
    if stage >= 3:
        N = counts(x, V); f.append(np.log((N + alpha_eff / V) / (N.sum(-1, keepdims=True) + alpha_eff)))
    return np.concatenate(f, -1)


def fit_stage(x: np.ndarray, V: int, stage: int, lam: float, alpha_eff: float, W0: np.ndarray | None = None) -> Solution:
    """Regularised readout on the training corpus: mean loss over all (context, next token) pairs."""
    F = phi(x[:, :-1], V, stage, alpha_eff); return solve(F.reshape(-1, F.shape[-1]), np.eye(V)[x[:, 1:].ravel()], lam, W0=W0)


def predict(sol: Solution | None, x: np.ndarray, V: int, stage: int, alpha_eff: float) -> np.ndarray:
    if stage == 0 or sol is None:
        return np.full((*x.shape, V), 1 / V)
    return softmax(phi(x, V, stage, alpha_eff) @ sol.W.T, axis=-1)


def gain(sol: Solution | None, x: np.ndarray, V: int, stage: int, alpha_eff: float) -> float:
    """Growth rate of the features that enter at stage+1: top singular value of E[(target - q) (new phi)^T],
    centred so that a constant direction already fitted by the bias does not count."""
    q = predict(sol, x[:, :-1], V, stage, alpha_eff).reshape(-1, V); F = phi(x[:, :-1], V, stage + 1, alpha_eff); F = F.reshape(-1, F.shape[-1])
    old = 0 if stage == 0 else phi(x[:1, :1], V, stage, alpha_eff).shape[-1]; new = F[:, old:]
    if stage:
        new = new - new.mean(0)
    return float(np.linalg.svd((np.eye(V)[x[:, 1:].ravel()] - q).T @ new / len(q), compute_uv=False)[0])
