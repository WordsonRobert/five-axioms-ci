"""python -m fiveax.budget --config C --runs N --cap-hours H   Times a short prefix here and extrapolates; exit 1 if over cap."""
from __future__ import annotations
import argparse, dataclasses, sys, time
from pathlib import Path
import yaml
from fiveax.data.universe import UniverseConfig, corpus
from fiveax.train.trainer import TrainConfig, train


def main() -> None:
    ap = argparse.ArgumentParser(); ap.add_argument("--config", required=True); ap.add_argument("--runs", type=int, required=True)
    ap.add_argument("--cap-hours", type=float, required=True); a = ap.parse_args()
    raw = yaml.safe_load(Path(a.config).read_text()); u, t = UniverseConfig(**raw["universe"]), TrainConfig(**raw["train"]); data, _ = corpus(u)
    n = min(30, t.steps); train(dataclasses.replace(t, steps=3), data, u.vocab); s = time.time(); train(dataclasses.replace(t, steps=n), data, u.vocab)
    h = (time.time() - s) / n * t.steps * a.runs / 3600
    print(f"{h:.2f} machine-hours for {a.runs} runs on this device (cap {a.cap_hours})"); sys.exit(h > a.cap_hours)


if __name__ == "__main__":
    main()
