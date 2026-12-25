"""E2: small transformer. mlp=False gives the attention-only rung; mlp=True adds the MLP rung.
The 4-layer ~10M-parameter GPT rung is Transformer(V, d=448, layers=4, heads=8, mlp=True) and needs a GPU to train."""
from __future__ import annotations
import torch
from torch import nn


class Block(nn.Module):
    def __init__(self, d: int, heads: int, mlp: bool) -> None:
        super().__init__()
        self.h = heads
        self.ln1, self.qkv, self.o = nn.LayerNorm(d), nn.Linear(d, 3 * d, bias=False), nn.Linear(d, d, bias=False)
        self.mlp = nn.Sequential(nn.LayerNorm(d), nn.Linear(d, 4 * d), nn.GELU(), nn.Linear(4 * d, d)) if mlp else None

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        B, T, d = x.shape
        q, k, v = (a.view(B, T, self.h, -1).transpose(1, 2) for a in self.qkv(self.ln1(x)).split(d, -1))
        a = q @ k.transpose(-1, -2) / q.shape[-1] ** 0.5
        a = a.masked_fill(torch.ones(T, T, dtype=torch.bool, device=x.device).triu(1), float("-inf")).softmax(-1)
        x = x + self.o((a @ v).transpose(1, 2).reshape(B, T, d))
        return x if self.mlp is None else x + self.mlp(x)


class Transformer(nn.Module):
    def __init__(self, vocab: int, d: int = 64, layers: int = 2, heads: int = 1, max_len: int = 64,
                 mlp: bool = False, init_scale: float = 0.02) -> None:
        super().__init__()
        self.tok, self.pos = nn.Embedding(vocab, d), nn.Embedding(max_len, d)
        self.blocks = nn.ModuleList(Block(d, heads, mlp) for _ in range(layers))
        self.ln, self.head = nn.LayerNorm(d), nn.Linear(d, vocab, bias=False)
        for p in self.parameters():
            if p.ndim > 1:
                nn.init.normal_(p, std=init_scale)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h = self.tok(x) + self.pos(torch.arange(x.shape[1], device=x.device))
        for b in self.blocks:
            h = b(h)
        return self.head(self.ln(h))
