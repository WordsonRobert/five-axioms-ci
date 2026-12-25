"""Branch B (explain/AMENDMENTS.md A3) read-off for attn_only.Transformer (pre-LN blocks, final LN, 1 head, no biases in qkv/o/head).
Every table is an exact function of the weights; nothing is fitted to network outputs.

Mechanistic layer 1: position j attends to prev(j) = max(j-1, 0), so the residual after layer 1 is the K*K*T table
    R1[a, b, j] = h0(b, j) + LN1(h0(a, prev j)) OV1,   h0(b, j) = E[b] + P[j],   a = x_{prev j}, b = x_j,
and the layer-2 LN input is exact: G2[a, b, j] = LN2(R1[a, b, j]).
Layer-2 score s(i, j) = (G2_i Wq2) . (G2_j Wk2) / sqrt(d).
Read-off (the section-4 definitions applied to this score):
    beta    = mean over j >= 1, i >= j of  E[s | x_{j-1} = x_i] - E[s | x_{j-1} != x_i]  (independent uniform tokens),
    p(i, j) = E[s(i, j)] - beta/K   (j >= 1),   p(i, 0) = E[s(i, 0)].
Mechanistic scores beta*[j>=1, x_{j-1}=x_i] + p(i, j); values Vt[a, b, j] = G2[a, b, j] OV2; output M = LNf(R1_i + sum_j a_ij Vt_j) U."""
from __future__ import annotations
import itertools
from dataclasses import dataclass
from typing import Any
import numpy as np
import torch
from typing import cast
from fiveax.models.attn_only import Block, Transformer

Arr = np.ndarray[Any, np.dtype[np.float64]]


def f(t: torch.Tensor) -> Arr:
    return t.detach().double().numpy()


def ln(x: Arr, g: Arr, b: Arr, eps: float = 1e-5) -> Arr:
    mu = x.mean(-1, keepdims=True); v = ((x - mu) ** 2).mean(-1, keepdims=True)
    return (x - mu) / np.sqrt(v + eps) * g + b


def prev(i: int) -> int:
    return max(i - 1, 0)


@dataclass
class W:
    E: Arr; P: Arr; U: Arr; d: int
    ln: list[tuple[Arr, Arr]]          # LN1 (block 0), LN2 (block 1), LNf
    Wq: list[Arr]; Wk: list[Arr]; Wv: list[Arr]; Wo: list[Arr]


def weights(m: Transformer) -> W:
    d = m.tok.weight.shape[1]; blocks = [cast(Block, b) for b in m.blocks]
    qkv = [f(b.qkv.weight) for b in blocks]
    return W(E=f(m.tok.weight), P=f(m.pos.weight), U=f(m.head.weight).T, d=d,
             ln=[(f(b.ln1.weight), f(b.ln1.bias)) for b in blocks] + [(f(m.ln.weight), f(m.ln.bias))],
             Wq=[q[:d].T for q in qkv], Wk=[q[d:2 * d].T for q in qkv], Wv=[q[2 * d:].T for q in qkv], Wo=[f(b.o.weight).T for b in blocks])


@dataclass
class Readoff:
    R1: Arr     # [K, K, T, d]
    G2: Arr     # [K, K, T, d]
    Q2: Arr     # [K, K, T, d]   G2 Wq2 / sqrt(d)
    K2: Arr     # [K, K, T, d]   G2 Wk2
    Vt: Arr     # [K, K, T, d]   G2 OV2
    beta: float
    p: Arr      # [T, T]
    sigma: float
    q_tok: Arr  # [K, d]  A4: mean_{a,i} Q2[a,b,i] - mean Q2
    q_pos: Arr  # [T, d]  A4: mean_{a,b} Q2[a,b,i]


def tables(w: W, T: int) -> tuple[Arr, Arr]:
    E, P = w.E, w.P[:T]; K = E.shape[0]
    h0 = E[:, None, :] + P[None]                                       # [K, T, d]
    u0 = ln(h0, *w.ln[0]); OV1 = w.Wv[0] @ w.Wo[0]
    pj = [prev(j) for j in range(T)]
    R1 = h0[None, :, :, :] + (u0[:, pj, :] @ OV1)[:, None, :, :]       # [a, b, j, d]
    return R1, ln(R1, *w.ln[1])


def expect_score(Q2: Arr, K2: Arr, i: int, j: int, K: int) -> tuple[float, float, float]:
    """(E s, E[s | match], E[s | no match]) under independent uniform tokens at the distinct positions among (prev i, i, prev j, j)."""
    slots = [prev(i), i, prev(j), j]; pos = sorted(set(slots)); idx = [pos.index(s) for s in slots]
    asg = np.array(list(itertools.product(range(K), repeat=len(pos))))
    a, b, c, e = (asg[:, k] for k in idx)
    s = np.einsum("nd,nd->n", Q2[a, b, i], K2[c, e, j])
    if j == 0:
        return float(s.mean()), float("nan"), float("nan")
    mt = c == b
    return float(s.mean()), float(s[mt].mean()), float(s[~mt].mean())


def readoff(m: Transformer, T: int) -> Readoff:
    w = weights(m); K = w.E.shape[0]
    R1, G2 = tables(w, T); Q2 = G2 @ w.Wq[1] / np.sqrt(w.d); K2 = G2 @ w.Wk[1]; Vt = G2 @ (w.Wv[1] @ w.Wo[1])
    Es = np.zeros((T, T)); diffs = []
    for i in range(T):
        for j in range(i + 1):
            es, e1, e0 = expect_score(Q2, K2, i, j, K); Es[i, j] = es
            if j >= 1:
                diffs.append(e1 - e0)
    beta = float(np.mean(diffs)); p = Es.copy(); p[:, 1:] -= beta / K
    p = np.tril(p)
    sigma = float(np.mean([p[i, 0] - p[i, 1:i + 1].mean() for i in range(1, T)]))
    q_tok = Q2.mean(axis=(0, 2)) - Q2.mean(axis=(0, 1, 2)); q_pos = Q2.mean(axis=(0, 1))
    return Readoff(R1=R1, G2=G2, Q2=Q2, K2=K2, Vt=Vt, beta=beta, p=p, sigma=sigma, q_tok=q_tok, q_pos=q_pos)


def _idx(x: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    n, T = x.shape; pv = np.concatenate([x[:, :1], x[:, :-1]], 1); return pv, x, np.broadcast_to(np.arange(T), (n, T))


def scores_M(R: Readoff, x: np.ndarray) -> Arr:
    """A4 mechanistic layer-2 scores: (q_tok[x_i] + q_pos[i]) . K2[x_{prev j}, x_j, j]."""
    pv, cur, jj = _idx(x); T = x.shape[1]
    out: Arr = np.einsum("nid,njd->nij", R.q_tok[cur] + R.q_pos[:T][None], R.K2[pv, cur, jj]); return out


def mech_logits(w: W, R: Readoff, x: np.ndarray, scores: str = "readoff") -> Arr:
    """scores='readoff': the A4 mechanism M. 'exact': exact layer-2 scores on the mechanistic layer-1 residual (isolates L1).
    'beta': the pre-registered section-4 form beta*match + p(i, j) (reported, superseded by A4)."""
    n, T = x.shape; pv, cur, jj = _idx(x); causal = np.tril(np.ones((T, T), bool))
    if scores == "exact":
        s = np.einsum("nid,njd->nij", R.Q2[pv, cur, jj], R.K2[pv, cur, jj])
    elif scores == "readoff":
        s = scores_M(R, x)
    else:
        mt = pv[:, None, :] == x[:, :, None]; mt[:, :, 0] = False
        s = R.beta * mt + R.p[None]
    s = np.where(causal, s, -np.inf); a = np.exp(s - s.max(-1, keepdims=True)); a /= a.sum(-1, keepdims=True)
    h2 = R.R1[pv, cur, jj] + a @ R.Vt[pv, cur, jj]
    out: Arr = ln(h2, *w.ln[2]) @ w.U
    return out


def net_forward(m: Transformer, x: np.ndarray, chunk: int = 2048) -> tuple[Arr, list[Arr], list[Arr]]:
    """Network logits plus each block's attention and LN-input residual (float64)."""
    md = m.double(); outs: list[Arr] = []; A: list[list[Arr]] = [[], []]; H: list[list[Arr]] = [[], []]
    with torch.no_grad():
        for s0 in range(0, len(x), chunk):
            xb = torch.as_tensor(x[s0:s0 + chunk]); T = xb.shape[1]
            h = md.tok(xb) + md.pos(torch.arange(T))
            for l, b in enumerate(cast(Block, bb) for bb in md.blocks):
                H[l].append(h.numpy().copy()); B, T_, d = h.shape
                q, k, v = (t.view(B, T_, 1, -1).transpose(1, 2) for t in b.qkv(b.ln1(h)).split(d, -1))
                a = (q @ k.transpose(-1, -2) / q.shape[-1] ** 0.5).masked_fill(torch.ones(T_, T_, dtype=torch.bool).triu(1), float("-inf")).softmax(-1)
                A[l].append(a[:, 0].numpy()); h = b(h)
            outs.append(md.head(md.ln(h)).numpy())
    return np.concatenate(outs), [np.concatenate(a) for a in A], [np.concatenate(h) for h in H]


def regime(x: np.ndarray) -> np.ndarray:
    """N_c(x_i) = #{1 <= j <= i : x_{j-1} = x_i}, capped at 2."""
    pv = np.concatenate([x[:, :1], x[:, :-1]], 1); mt = pv[:, None, :] == x[:, :, None]; mt[:, :, 0] = False
    r: np.ndarray = np.minimum(np.tril(mt).sum(-1), 2)
    return r
