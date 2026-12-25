"""E1 / A0: the document generator.

Q(s,.) is a fixed global transition table. Document d draws its own chain P_d(s,.) ~ Dir(alpha Q(s,.)),
emits a length-T sequence, and may carry one fact: a (key, value) token pair whose key follows a Zipf law.
Every document's randomness comes from SeedSequence(global_seed, spawn_key=(stream, d)), so document d is
the same whatever the corpus size or generation order.
"""
from __future__ import annotations
from dataclasses import dataclass
import numpy as np


@dataclass(frozen=True)
class UniverseConfig:
    K: int = 8                 # chain vocabulary
    T: int = 64                # sequence length
    alpha: float = 4.0         # concentration of P_d around Q
    n_docs: int = 1024
    n_keys: int = 0            # 0 disables facts; keys are tokens K..K+n_keys-1, values are chain tokens
    zipf_s: float = 1.0
    fact_prob: float = 0.0
    seed: int = 0

    @property
    def vocab(self) -> int:
        return self.K + self.n_keys


def _rng(cfg: UniverseConfig, stream: int, i: int = 0) -> np.random.Generator:
    return np.random.default_rng(np.random.SeedSequence(cfg.seed, spawn_key=(stream, i)))


def global_table(cfg: UniverseConfig) -> np.ndarray:
    """Q, bounded away from zero so every posterior is well defined."""
    q = _rng(cfg, 0).dirichlet(np.ones(cfg.K), size=cfg.K)
    return 0.9 * q + 0.1 / cfg.K


def fact_table(cfg: UniverseConfig) -> np.ndarray:
    return _rng(cfg, 1).integers(cfg.K, size=cfg.n_keys)


def zipf_pmf(cfg: UniverseConfig) -> np.ndarray:
    p = np.arange(1, cfg.n_keys + 1, dtype=float) ** -cfg.zipf_s
    return p / p.sum()


@dataclass(frozen=True)
class Document:
    tokens: np.ndarray
    P: np.ndarray
    key: int                   # -1 if no fact
    pos: int


def document(cfg: UniverseConfig, d: int, stream: int = 2) -> Document:
    r = _rng(cfg, stream, d)
    P = np.stack([r.dirichlet(cfg.alpha * row) for row in global_table(cfg)])
    x = np.empty(cfg.T, dtype=np.int64); x[0] = r.integers(cfg.K)
    cdf, u = P.cumsum(1), r.random(cfg.T)
    for t in range(1, cfg.T):
        x[t] = min(int((u[t] > cdf[x[t - 1]]).sum()), cfg.K - 1)
    key, pos = -1, -1
    if cfg.n_keys and r.random() < cfg.fact_prob:
        key = int(r.choice(cfg.n_keys, p=zipf_pmf(cfg))); pos = int(r.integers(1, cfg.T - 1))
        x[pos], x[pos + 1] = cfg.K + key, fact_table(cfg)[key]
    return Document(x, P, key, pos)


def corpus(cfg: UniverseConfig, n: int | None = None, stream: int = 2) -> tuple[np.ndarray, np.ndarray]:
    """(tokens [n,T], fact key per doc). Use stream=3 for evaluation documents: disjoint randomness."""
    ds = [document(cfg, d, stream) for d in range(cfg.n_docs if n is None else n)]
    return np.stack([d.tokens for d in ds]), np.array([d.key for d in ds])
