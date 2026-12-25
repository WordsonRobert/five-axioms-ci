"""E0: train twice, compare parameter hashes bit for bit. Must be re-run on every machine that hosts LOO runs."""
from __future__ import annotations
import argparse, json, sys
from fiveax.data.universe import UniverseConfig, corpus
from fiveax.env import env_info
from fiveax.train.trainer import TrainConfig, param_hash, train


def main() -> None:
    ap = argparse.ArgumentParser(); ap.add_argument("--device", default="cpu"); ap.add_argument("--steps", type=int, default=100); a = ap.parse_args()
    u = UniverseConfig(n_docs=256, T=32); data, _ = corpus(u); r = {}
    for mlp in (False, True):
        c = TrainConfig(steps=a.steps, mlp=mlp, device=a.device); h = [param_hash(train(c, data, u.vocab).model) for _ in range(2)]
        r["mlp" if mlp else "attn"] = dict(equal=h[0] == h[1], hash=h[0])
    print(json.dumps(dict(env=env_info(), result=r), indent=1)); sys.exit(not all(v["equal"] for v in r.values()))


if __name__ == "__main__":
    main()
