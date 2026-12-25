"""E4: minimiser of sum_i w_i CE(W phi_i, target_i) + lam/2 |W|^2 (Lean: FiveAxioms.obj), with certificate.

Targets may be one-hot (training objective) or distributions (population objective).
Exact Newton for small problems, else L-BFGS then Newton-CG polish; raises unless |grad| <= gtol. By `iterate_certificate`, |W - W*| <= |grad|/lam.
"""
from __future__ import annotations
from dataclasses import dataclass
import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, cg
from scipy.special import logsumexp, softmax


@dataclass(frozen=True)
class Solution:
    W: np.ndarray            # [K, P], logits = W phi
    grad_norm: float
    cert: float              # proved bound on |W - W*|


def obj_grad(W: np.ndarray, Phi: np.ndarray, Y: np.ndarray, w: np.ndarray, lam: float) -> tuple[float, np.ndarray]:
    Z = Phi @ W.T
    f = float(w @ (logsumexp(Z, axis=1) - (Y * Z).sum(1)) + lam / 2 * (W ** 2).sum())
    return f, ((softmax(Z, axis=1) - Y) * w[:, None]).T @ Phi + lam * W


def hvp(W: np.ndarray, V: np.ndarray, Phi: np.ndarray, w: np.ndarray, lam: float) -> np.ndarray:
    p, dz = softmax(Phi @ W.T, axis=1), Phi @ V.T
    return ((p * (dz - (p * dz).sum(1, keepdims=True))) * w[:, None]).T @ Phi + lam * V


def _newton(W: np.ndarray, Phi: np.ndarray, Y: np.ndarray, w: np.ndarray, lam: float, gtol: float) -> np.ndarray:
    """Damped exact Newton for small K*P."""
    K, P = W.shape
    for _ in range(100):
        f, g = obj_grad(W, Phi, Y, w, lam)
        if np.linalg.norm(g) <= gtol:
            break
        p = softmax(Phi @ W.T, axis=1); H = np.zeros((K, P, K, P))
        for a in range(K):
            for b in range(a, K):
                H[a, :, b, :] = (Phi * (w * p[:, a] * ((a == b) - p[:, b]))[:, None]).T @ Phi
                H[b, :, a, :] = H[a, :, b, :].T
        d = np.linalg.solve(H.reshape(K * P, K * P) + lam * np.eye(K * P), g.ravel()).reshape(K, P); t = 1.0
        while t > 1e-6 and obj_grad(W - t * d, Phi, Y, w, lam)[0] > f - 1e-4 * t * float((g * d).sum()) + 1e-14:
            t /= 2
        W = W - t * d
    return W


def solve(Phi: np.ndarray, Y: np.ndarray, lam: float, w: np.ndarray | None = None,
          W0: np.ndarray | None = None, gtol: float = 1e-8) -> Solution:
    if lam <= 0:
        raise ValueError("lam must be positive: at lam=0 the minimiser is not unique (softmax gauge)")
    n, P = Phi.shape; K = Y.shape[1]
    w = np.full(n, 1 / n) if w is None else w
    def fun(v: np.ndarray) -> tuple[float, np.ndarray]:
        f, g = obj_grad(v.reshape(K, P), Phi, Y, w, lam); return f, g.ravel()
    v = np.zeros(K * P) if W0 is None else W0.ravel().copy()
    if K * P <= 1200:
        v = _newton(v.reshape(K, P), Phi, Y, w, lam, gtol / 10).ravel()
    else:
        v = minimize(fun, v, jac=True, method="L-BFGS-B", options=dict(maxiter=5000, ftol=1e-16, gtol=1e-9)).x
    for _ in range(30):
        g = fun(v)[1]; gn = float(np.linalg.norm(g))
        if gn <= gtol:
            return Solution(v.reshape(K, P), gn, gn / lam)
        W = v.reshape(K, P)
        H = LinearOperator((K * P, K * P), dtype=np.float64, matvec=lambda u: hvp(W, u.reshape(K, P), Phi, w, lam).ravel())
        v = v - cg(H, g, rtol=1e-4, maxiter=1000)[0]
    raise RuntimeError(f"no certificate: |grad| = {gn:.2e} > {gtol:.0e}")
