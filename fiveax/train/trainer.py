"""E3: trainer with common-random-number deletion.

Batch schedule and initialisation depend only on the seed. Deleting document d gives its tokens loss
weight 0 while the normaliser stays fixed, so a deleted run differs from the base only through d's gradient.
That is Lean's `maskedWeights`, so certificates must come from `certified_removal_masked`,
not from the renormalised T2.4.
"""
from __future__ import annotations
import hashlib, os
os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
from collections.abc import Callable, Collection
from dataclasses import dataclass, field
import numpy as np
import torch
from torch.nn import functional as F
from fiveax.models.attn_only import Transformer
from fiveax.models.explain_net import ExplainNet


def build(cfg: "TrainConfig", vocab: int, max_len: int) -> torch.nn.Module:
    if cfg.arch == "explain":
        return ExplainNet(vocab, cfg.d, cfg.layers, max_len, cfg.mlp, cfg.init_scale)
    if cfg.arch == "gpt":
        return Transformer(vocab, cfg.d, cfg.layers, cfg.heads, max_len, cfg.mlp, cfg.init_scale)
    raise ValueError(cfg.arch)


@dataclass(frozen=True)
class TrainConfig:
    steps: int = 1000
    batch: int = 64
    lr: float = 3e-3
    weight_decay: float = 0.0       # decoupled (AdamW). Proposed grid: keep 0 and use l2.
    l2: float = 0.0                 # coupled: loss += l2/2 * |params|^2, so the penalty strength is a known input
    optimizer: str = "adamw"        # "adamw" or "sgd" (no momentum; the timing arm)
    d: int = 64
    layers: int = 2
    heads: int = 1
    mlp: bool = False
    init_scale: float = 0.02
    seed: int = 0
    log_every: int = 50
    device: str = "cpu"
    lr_schedule: str = "constant"   # "constant" or "cosine" (linear warmup over `warmup` steps, then cosine to 0 at `steps`)
    warmup: int = 0
    arch: str = "gpt"               # "gpt" (attn_only.Transformer, LayerNorm) or "explain" (ExplainNet, no LayerNorm; Locking-In plan)


@dataclass
class Result:
    model: torch.nn.Module
    steps: list[int] = field(default_factory=list)
    loss: list[float] = field(default_factory=list)
    snapshots: dict[int, dict[str, torch.Tensor]] = field(default_factory=dict)
    final_step: int = 0


def param_hash(m: torch.nn.Module) -> str:
    h = hashlib.sha256()
    for n, p in sorted(m.state_dict().items()):
        h.update(n.encode()); h.update(p.detach().cpu().numpy().tobytes())
    return h.hexdigest()


def schedule(cfg: TrainConfig, n_docs: int) -> np.ndarray:
    return np.random.default_rng(np.random.SeedSequence(cfg.seed, spawn_key=(9,))).integers(n_docs, size=(cfg.steps, cfg.batch))


def train(cfg: TrainConfig, data: np.ndarray, vocab: int, delete: Collection[int] = (),
          snapshot_at: Collection[int] = (), stop: Callable[[int, torch.nn.Module], bool] | None = None) -> Result:
    """`stop(step, model)` is called every `log_every` steps; returning True ends training there (the convergence rule)."""
    torch.use_deterministic_algorithms(True); torch.manual_seed(cfg.seed)
    m = build(cfg, vocab, data.shape[1]).to(cfg.device)
    if cfg.optimizer == "adamw":
        opt: torch.optim.Optimizer = torch.optim.AdamW(m.parameters(), cfg.lr, weight_decay=cfg.weight_decay)
    elif cfg.optimizer == "sgd":
        if cfg.weight_decay:
            raise ValueError("sgd arm: use l2, not weight_decay")
        opt = torch.optim.SGD(m.parameters(), cfg.lr, momentum=0.0)
    else:
        raise ValueError(cfg.optimizer)
    lrs = None
    if cfg.lr_schedule == "cosine":
        lrs = torch.optim.lr_scheduler.LambdaLR(opt, lambda s: min(1.0, (s + 1) / max(cfg.warmup, 1)) * 0.5 * (1 + np.cos(np.pi * min(s, cfg.steps) / cfg.steps)))
    elif cfg.lr_schedule != "constant":
        raise ValueError(cfg.lr_schedule)
    X, sched, res = torch.as_tensor(data, device=cfg.device), schedule(cfg, len(data)), Result(m)
    keep = np.ones(len(data), dtype=np.float32); keep[list(delete)] = 0
    for s in range(cfg.steps + 1):
        if s in snapshot_at:
            res.snapshots[s] = {k: v.detach().clone() for k, v in m.state_dict().items()}
        if s == cfg.steps or (stop is not None and s and s % cfg.log_every == 0 and stop(s, m)):
            res.final_step = s
            return res
        x = X[sched[s]]; w = torch.as_tensor(keep[sched[s]], device=cfg.device)
        ce = F.cross_entropy(m(x[:, :-1]).transpose(1, 2), x[:, 1:], reduction="none").mean(1)
        loss = (ce * w).sum() / cfg.batch                       # fixed normaliser
        total = loss + cfg.l2 / 2 * sum((p * p).sum() for p in m.parameters()) if cfg.l2 else loss
        opt.zero_grad(); total.backward(); opt.step()
        if lrs is not None:
            lrs.step()
        if s % cfg.log_every == 0:
            res.steps.append(s); res.loss.append(float(loss.detach()))
    return res


@torch.no_grad()
def predict(m: torch.nn.Module, x: np.ndarray) -> np.ndarray:
    return m(torch.as_tensor(x, device=next(m.parameters()).device)).double().softmax(-1).cpu().numpy()
