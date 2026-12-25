"""Round-3 analysis data: runs in the run worktree whose config uses the round-3 convergence rule."""
import glob
import numpy as np, torch, yaml
from fiveax.data import bayes, universe
from fiveax.models.attn_only import Transformer
from fiveax.train import trainer

RUNS = "/home/user/fa-runs/results"


def runs(kind: str) -> list[str]:
    out = []
    for d in sorted(glob.glob(f"{RUNS}/{kind}-*")):
        try:
            c = yaml.safe_load(open(d + "/config.yaml")); done = glob.glob(d + "/metrics.json")
        except FileNotFoundError:
            continue
        if done and c.get("converge", {}).get("rule") == "final20":
            out.append(d)
    return out


def load(d: str, ckpt: str = "final.pt") -> tuple[Transformer, universe.UniverseConfig]:
    c = yaml.safe_load(open(d + "/config.yaml")); u = universe.UniverseConfig(**c["universe"]); t = trainer.TrainConfig(**c["train"])
    m = Transformer(u.vocab, t.d, t.layers, t.heads, u.T, t.mlp); m.load_state_dict(torch.load(f"{d}/checkpoints/{ckpt}")); return m, u


def preds(ds: list[str], E: np.ndarray, ckpt: str = "final.pt") -> np.ndarray:
    return np.stack([trainer.predict(load(d, ckpt)[0], E) for d in ds])


def bayes_for(u: universe.UniverseConfig, E: np.ndarray) -> np.ndarray:
    return bayes.pstar(E, universe.global_table(u), u.alpha)
