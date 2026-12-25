"""D0 data: calibration centre only."""
import glob
import numpy as np, torch, yaml
from fiveax.data import bayes, universe
from fiveax.models.attn_only import Transformer
from fiveax.train import trainer

DIRS = sorted(glob.glob("results/calib16k-*")); RAW = yaml.safe_load(open(DIRS[0] + "/config.yaml")); assert RAW["split"] == "calib"
U, TC = universe.UniverseConfig(**RAW["universe"]), trainer.TrainConfig(**RAW["train"]); V = U.vocab; Q = universe.global_table(U)
E = universe.corpus(U, 1024, stream=5)[0]; X = universe.corpus(U, 1024)[0]


def seeds() -> np.ndarray:
    out = []
    for d in DIRS:
        m = Transformer(V, TC.d, TC.layers, TC.heads, U.T, TC.mlp); m.load_state_dict(torch.load(d + "/checkpoints/final.pt")); out.append(trainer.predict(m, E))
    return np.stack(out)


P = seeds(); B = bayes.pstar(E, Q, U.alpha); N = bayes.counts(E, V); NS = N.sum(-1)
