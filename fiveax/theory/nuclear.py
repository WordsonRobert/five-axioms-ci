"""min_W sum_i w_i CE(W phi_i, target_i) + lam |W|_*  (nuclear norm). L2 on factors W = A B induces this penalty:
min over factorisations of lam/2 (|A|^2 + |B|^2) = lam |W|_*. FISTA with restart; stops on the prox-gradient residual."""
from __future__ import annotations
import numpy as np
from fiveax.theory.plateau_solver import obj_grad


def svt(W: np.ndarray, t: float) -> np.ndarray:
    u, s, v = np.linalg.svd(W, full_matrices=False); return (u * np.maximum(s - t, 0)) @ v


def solve_nuclear(Phi: np.ndarray, Y: np.ndarray, lam: float, W0: np.ndarray | None = None, w: np.ndarray | None = None,
                  tol: float = 1e-6, max_iter: int = 20000) -> tuple[np.ndarray, float]:
    n = len(Phi); w = np.full(n, 1 / n) if w is None else w
    L = 0.5 * float(np.linalg.eigvalsh((Phi * w[:, None]).T @ Phi)[-1])   # softmax Hessian <= 1/2 I
    W = np.zeros((Y.shape[1], Phi.shape[1])) if W0 is None else W0.copy(); Z, t, r = W.copy(), 1.0, np.inf
    for _ in range(max_iter):
        U = svt(Z - obj_grad(Z, Phi, Y, w, 0.0)[1] / L, lam / L); r = L * float(np.linalg.norm(U - Z))
        if r <= tol:
            return U, r
        if float(((Z - U) * (U - W)).sum()) > 0:
            t = 1.0
        t1 = (1 + np.sqrt(1 + 4 * t * t)) / 2; Z = U + (t - 1) / t1 * (U - W); W, t = U, t1
    return W, r


def solve_factored(Phi: np.ndarray, Y: np.ndarray, lam: float, W0: np.ndarray | None = None, max_iter: int = 3000) -> tuple[np.ndarray, float]:
    """Same minimiser via W = A B with full inner dimension and lam/2 (|A|^2 + |B|^2), L-BFGS, then one prox step.
    The returned residual is solve_nuclear's certificate for the convex problem, so a bad local solution would show up there."""
    from scipy.optimize import minimize
    n, P = Phi.shape; K = Y.shape[1]; r = min(K, P); w = np.full(n, 1 / n)
    W = np.random.default_rng(0).normal(0, 1e-2, (K, P)) + (0 if W0 is None else W0)
    u, s, v = np.linalg.svd(W, full_matrices=False); q = np.sqrt(s); x0 = np.concatenate([(u * q).ravel(), (q[:, None] * v).ravel()])

    def f(x: np.ndarray) -> tuple[float, np.ndarray]:
        A, B = x[:K * r].reshape(K, r), x[K * r:].reshape(r, P); val, G = obj_grad(A @ B, Phi, Y, w, 0.0)
        return val + lam / 2 * float(x @ x), np.concatenate([(G @ B.T + lam * A).ravel(), (A.T @ G + lam * B).ravel()])
    x = minimize(f, x0, jac=True, method="L-BFGS-B", options=dict(maxiter=max_iter, maxfun=2 * max_iter, maxcor=40, ftol=0, gtol=1e-8)).x
    W = x[:K * r].reshape(K, r) @ x[K * r:].reshape(r, P); L = 0.5 * float(np.linalg.eigvalsh((Phi * w[:, None]).T @ Phi)[-1])
    U = svt(W - obj_grad(W, Phi, Y, w, 0.0)[1] / L, lam / L); return U, L * float(np.linalg.norm(U - W))
