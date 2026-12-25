"""ExplainNet: the Locking-In target architecture (explain/EXPLAIN_PREREG.md §1). Row-vector convention, no LayerNorm, no biases.
h0_j = E[x_j] + P[j];  per layer: s_ij = h_i Wq Wk^T h_j^T / sqrt(d) (causal softmax), h_i += sum_j a_ij h_j Wv Wo;  optional MLP h += relu(h W1) W2;
logits = h U (U untied)."""
from __future__ import annotations
import torch
from torch import nn


def g(*s: int) -> nn.Parameter:
    return nn.Parameter(torch.empty(*s))


class ExplainNet(nn.Module):
    def __init__(self, vocab: int, d: int = 16, layers: int = 2, max_len: int = 32, mlp: bool = False, init_scale: float = 0.02) -> None:
        super().__init__()
        self.d, self.nl, self.has_mlp = d, layers, mlp
        self.E, self.P, self.U = g(vocab, d), g(max_len, d), g(d, vocab)
        self.Wq, self.Wk, self.Wv, self.Wo = (nn.ParameterList(g(d, d) for _ in range(layers)) for _ in range(4))
        self.W1 = nn.ParameterList(g(d, 4 * d) for _ in range(layers)) if mlp else None
        self.W2 = nn.ParameterList(g(4 * d, d) for _ in range(layers)) if mlp else None
        for p in self.parameters():
            nn.init.normal_(p, std=init_scale)

    def attn(self, h: torch.Tensor, l: int) -> torch.Tensor:
        T = h.shape[1]
        s = (h @ self.Wq[l]) @ (h @ self.Wk[l]).transpose(-1, -2) / self.d ** 0.5
        return s.masked_fill(torch.ones(T, T, dtype=torch.bool, device=h.device).triu(1), float("-inf")).softmax(-1)

    def forward(self, x: torch.Tensor, return_attn: bool = False):  # type: ignore[no-untyped-def]
        h = self.E[x] + self.P[: x.shape[1]]; As = []
        for l in range(self.nl):
            a = self.attn(h, l); As.append(a)
            h = h + a @ (h @ self.Wv[l] @ self.Wo[l])
            if self.W1 is not None and self.W2 is not None:
                h = h + torch.relu(h @ self.W1[l]) @ self.W2[l]
        out = h @ self.U
        return (out, As) if return_attn else out
