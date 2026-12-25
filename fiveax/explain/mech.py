"""Read-off and mechanistic model for ExplainNet (explain/EXPLAIN_PREREG.md §4). Every quantity is an exact function of the weights (float64 here;
exact dyadic rationals in the certificate path). Nothing is fitted to network outputs."""
from __future__ import annotations
from dataclasses import dataclass
from typing import Any
import numpy as np
import torch
from fiveax.data import bayes
from fiveax.models.explain_net import ExplainNet

Arr = np.ndarray[Any, np.dtype[np.float64]]


@dataclass
class Readoff:
    beta: float
    p: Arr        # [T, T], p[i, j] for j <= i (upper triangle unused)
    sigma: float
    D: Arr        # [K, K]
    D1: Arr
    b: Arr        # [T, K]
    V: Arr
    V1: Arr
    v: Arr        # [T, K]
    B: Arr        # [K, K] induction block E G F^T


def f(t: torch.Tensor) -> Arr:
    return t.detach().double().numpy()


def prev(i: int) -> int:
    return max(i - 1, 0)


def weights(m: ExplainNet) -> dict[str, Any]:
    return dict(E=f(m.E), P=f(m.P), U=f(m.U), Wq=[f(w) for w in m.Wq], Wk=[f(w) for w in m.Wk], Wv=[f(w) for w in m.Wv], Wo=[f(w) for w in m.Wo], d=m.d)


def readoff(m: ExplainNet) -> Readoff:
    w = weights(m); E, P, U = w["E"], w["P"], w["U"]; K, T = E.shape[0], P.shape[0]
    OV1, OV2 = w["Wv"][0] @ w["Wo"][0], w["Wv"][1] @ w["Wo"][1]; G = w["Wq"][1] @ w["Wk"][1].T / np.sqrt(w["d"])
    F = E @ OV1; B = E @ G @ F.T
    beta = float(np.mean(np.diag(B)) - (B.sum() - np.trace(B)) / (K * K - K))
    r = np.stack([P[i] + P[prev(i)] @ OV1 for i in range(T)]); s = r.copy()      # positional parts of query and key (same form)
    # query slots: (A=E @ pos i), (C=E OV1 @ pos prev(i)), r_i ; key slots: (F=E OV1 @ pos prev(j)), (E @ pos j), s_j
    def ex(u: Arr, pu: int, wv: Arr, pw: int) -> float:          # E[u[x_pu] G wv[x_pw]^T] under independent uniform tokens
        return float(np.mean(np.einsum("ad,de,ae->a", u, G, wv)) if pu == pw else u.mean(0) @ G @ wv.mean(0))
    p = np.zeros((T, T))
    for i in range(T):
        qs = [(E, i), (F, prev(i))]
        for j in range(i + 1):
            ks = [(F, prev(j)), (E, j)]
            val = sum(ex(u, pu, wv, pw) for u, pu in qs for wv, pw in ks)
            val += sum(float(u.mean(0) @ G @ s[j]) for u, _ in qs) + sum(float(r[i] @ G @ wv.mean(0)) for wv, _ in ks) + float(r[i] @ G @ s[j])
            p[i, j] = val - (beta / K if j >= 1 else 0.0)
    sigma = float(np.mean([p[i, 0] - p[i, 1:i + 1].mean() for i in range(1, T)]))
    return Readoff(beta=beta, p=p, sigma=sigma, D=E @ U, D1=F @ U, b=r @ U, V=E @ OV2 @ U, V1=F @ OV2 @ U, v=r @ OV2 @ U, B=B)


def mech_logits(R: Readoff, x: np.ndarray, beta: float | None = None, flat_p: bool = False, minimal: bool = False) -> Arr:
    """M(c,i)_y for a batch x [n, T]. beta=np.inf restricts attention to matching positions (keeping p among them; positions with no mt fall
    back to finite-beta attention over all j). flat_p replaces p(i,j) by its causal row mean. minimal=True gives the plan's M_min (D and V only)."""
    n, T = x.shape; bt = R.beta if beta is None else beta
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1)
    mt = (pv[:, None, :] == x[:, :, None]); mt[:, :, 0] = False                     # [n, i, j]
    p = R.p[:T, :T].copy()
    if flat_p:
        for i in range(T):
            p[i, : i + 1] = p[i, : i + 1].mean()
    causal = np.tril(np.ones((T, T), bool))
    if np.isinf(bt):
        s = np.where(mt & causal, p[None], -np.inf)
        none = ~(mt & causal).any(-1)
        s = np.where(none[..., None], np.where(causal, R.beta * mt + p[None], -np.inf), s)
    else:
        s = np.where(causal, bt * mt + p[None], -np.inf)
    a = np.exp(s - s.max(-1, keepdims=True)); a /= a.sum(-1, keepdims=True)
    if minimal:
        return R.D[x] + a @ R.V[x]
    vals = R.V[x] + R.V1[pv] + R.v[:T][None]
    return R.D[x] + R.D1[pv] + R.b[:T][None] + a @ vals


def net_logits(m: ExplainNet, x: np.ndarray, chunk: int = 4096) -> Arr:
    md = m.double()
    with torch.no_grad():
        return np.concatenate([md(torch.as_tensor(x[s:s + chunk])).numpy() for s in range(0, len(x), chunk)])


def eps(a: Arr, b: Arr) -> Arr:
    """Centred l_inf logit difference per (n, i)."""
    d = a - b
    return np.abs(d - d.mean(-1, keepdims=True)).max(-1)


def softmax(z: Arr) -> Arr:
    e = np.exp(z - z.max(-1, keepdims=True))
    return e / e.sum(-1, keepdims=True)


def count_weight(p: Arr, x: np.ndarray, Q: Arr, alpha: float, bins: list[tuple[int, int]]) -> list[dict[str, float]]:
    """D0b count weight per bin of in-context count N (analysis/d0ab.py w_hat): sum (p-Q[s]).(hhat-Q[s]) / sum |hhat-Q[s]|^2; and the Bayes weight."""
    K = Q.shape[0]; C = bayes.counts(x, K); NS = C.sum(-1); hh = C / np.maximum(NS, 1)[..., None]; pri = Q[x]; dd = hh - pri
    num = ((p - pri) * dd).sum(-1); den = (dd * dd).sum(-1); out = []
    for lo, hi in bins:
        mk = (NS >= lo) & (NS <= hi) & (den > 0)
        out.append(dict(lo=lo, hi=hi, n=int(mk.sum()), w=float(num[mk].sum() / den[mk].sum()),
                        w_bayes=float((NS[mk] / (NS[mk] + alpha) * den[mk]).sum() / den[mk].sum())))
    return out
