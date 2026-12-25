"""Shared loaders for the Locking-In analyses."""
import glob, json
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.train import trainer

RUNS = "/home/user/fa-runs/results"


def runs(prefix: str) -> list[str]:
    return sorted(d.rsplit("/", 1)[0] for d in glob.glob(f"{RUNS}/{prefix}-s*-s*-*/metrics.json"))


def load(d: str):
    c = yaml.safe_load(open(d + "/config.yaml")); u = universe.UniverseConfig(**c["universe"]); t = trainer.TrainConfig(**c["train"])
    m = trainer.build(t, u.vocab, u.T); m.load_state_dict(torch.load(f"{d}/checkpoints/final.pt")); m.eval()
    return m, u, c, json.load(open(d + "/metrics.json"))
