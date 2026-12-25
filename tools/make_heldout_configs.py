#!/usr/bin/env python3
"""Write configs/heldout/<cond>-<arch>-s<seed>.yaml for the registered grid (GRID.yaml test x test_seeds x architectures), with the
round-3 registration protocol: independent data (stream 100+seed), convergence rule final20. Writing configs runs nothing; fiveax.run
refuses split=test until prereg-v1 verifies."""
import sys
from pathlib import Path
import yaml
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fiveax.prereg import grid  # noqa: E402

g = grid.load(); out = Path(__file__).resolve().parents[1] / "configs/heldout"; out.mkdir(parents=True, exist_ok=True); n = 0
for name in g["test"]:
    for arch in g["architectures"]:
        if name.startswith("init_") and arch != "attn":
            continue                                   # timing conditions: SGD arm, attention-only
        for seed in g["test_seeds"]:
            u, t = grid.condition(g, name, arch, seed)
            tr = {k: getattr(t, k) for k in t.__dataclass_fields__}
            if name.startswith("init_"):
                tr |= dict(optimizer="sgd", lr=g["timing_arm"]["lr"])
            cfg = dict(split="test", condition=name, n_eval=64, universe={k: getattr(u, k) for k in u.__dataclass_fields__},
                       train=tr | dict(steps=30000), data_stream=100 + seed,
                       converge=dict(rule="final20", every=500, tol=0.001, min_steps=5000, n_monitor=256))
            (out / f"{name}-{arch}-s{seed}.yaml").write_text(yaml.safe_dump(cfg, sort_keys=False)); n += 1
print(n, "configs ->", out)
