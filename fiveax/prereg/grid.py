from __future__ import annotations
from typing import Any
import yaml
from fiveax.data.universe import UniverseConfig
from fiveax.env import ROOT
from fiveax.train.trainer import TrainConfig


def load() -> dict[str, Any]:
    g: dict[str, Any] = yaml.safe_load((ROOT / "prereg/GRID.yaml").read_text()); return g


def condition(g: dict[str, Any], name: str, arch: str = "attn", seed: int = 0) -> tuple[UniverseConfig, TrainConfig]:
    o = {} if name == "centre" else g["test"][name]; c = g["centre"]
    return (UniverseConfig(**(c["universe"] | o.get("universe", {}))),
            TrainConfig(**(c["train"] | g["architectures"][arch] | o.get("train", {}) | {"seed": seed})))
