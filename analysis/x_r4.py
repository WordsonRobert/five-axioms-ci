"""A6 acceptance (a): per R4 candidate, all 5 seeds: layer-1 prev mass >= 0.85 and underweighting in the two largest-N bins (network only).
(b) is read from results/explain/e5-r4sK-s0.json (x_e5.py on seed 0). usage: x_r4.py r4s1 r4s2 ..."""
import json, sys
from pathlib import Path
import numpy as np, torch, yaml
from x_common import runs
from fiveax.data import universe
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]; out = {}
for pre in sys.argv[1:]:
    rows = []
    for d in runs(pre):
        c = yaml.safe_load(open(d + "/config.yaml")); u = universe.UniverseConfig(**c["universe"]); t = c["train"]; T = u.T - 1
        m = Transformer(u.vocab, d=t["d"], layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(d + "/checkpoints/final.pt")); m.eval()
        X = universe.corpus(u, 1024, stream=6)[0][:, :T]; L, A, _ = mech_ln.net_forward(m, X)
        prev = float(np.mean([A[0][:, i, i - 1].mean() for i in range(1, T)]))
        Q = universe.global_table(u); E5 = universe.corpus(u, 1024, stream=5)[0][:, :T]; L5, _, _ = mech_ln.net_forward(m, E5)
        bins = [(5, 7), (8, 10_000)] if T < 32 else ([(5, 9), (10, 10_000)])
        cw = mech.count_weight(mech.softmax(L5), E5, Q, u.alpha, bins)
        ok = prev >= 0.85 and all(b["w"] < b["w_bayes"] for b in cw)
        rows.append(dict(run=d.rsplit("/", 1)[1], prev=prev, w=cw, ok=ok))
        print(pre, rows[-1]["run"][:14], "prev %.3f" % prev, [(round(b["w"], 3), round(b["w_bayes"], 3)) for b in cw], ok, flush=True)
    a = len(rows) == 5 and all(r["ok"] for r in rows)
    e5p = ROOT / f"results/explain/e5-{pre}-s0-s0.json"; b = None
    if e5p.exists():
        J = json.load(open(e5p)); b = all(v["adv_max"] < J["logit_scale"] / 2 for k, v in J["cells"].items() if k.endswith("clean"))
    out[pre] = dict(a=a, b=b, rows=rows); print(pre, "a:", a, "b:", b)
json.dump(out, open(ROOT / "results/explain/accept-A6.json", "w"), indent=1)
