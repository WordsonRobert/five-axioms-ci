"""E4/E5 (Branch B) first pass: read-off for the A0 LN models; eps of M and of the L1-only substitution, per regime, on stream-6 contexts."""
import json, sys, time
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import mech, mech_ln
from fiveax.models.attn_only import Transformer

ROOT = Path(__file__).resolve().parents[1]; out = {}
n = int(sys.argv[1]) if len(sys.argv) > 1 else 4096
for s in range(5):
    dd = ROOT / f"explain/checkpoints/a0-s{s}"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
    t = c["train"]; m = Transformer(u.vocab, d=t["d"], layers=t["layers"], heads=t["heads"], max_len=u.T, mlp=t["mlp"])
    m.load_state_dict(torch.load(dd / "final.pt")); m.eval()
    t0 = time.time(); R = mech_ln.readoff(m, u.T); w = mech_ln.weights(m)
    X = universe.corpus(u, n, stream=6)[0]; net, A, _ = mech_ln.net_forward(m, X)
    reg = mech_ln.regime(X); sc = np.abs(net - net.mean(-1, keepdims=True)).max(-1)
    r = dict(beta=R.beta, sigma=R.sigma, readoff_s=time.time() - t0, logit_scale=float(sc.mean()),
             L1_prev=float(np.mean([A[0][:, i, i - 1].mean() for i in range(1, u.T)])))
    for name, M in (("M", mech_ln.mech_logits(w, R, X)), ("L1only", mech_ln.mech_logits(w, R, X, scores="exact"))):
        e = mech.eps(net, M)
        r[name] = dict(mean=float(e.mean()), p99=float(np.quantile(e, .99)), max=float(e.max()),
                       by_regime={str(k): dict(mean=float(e[reg == k].mean()), max=float(e[reg == k].max()), n=int((reg == k).sum())) for k in range(3)})
    out[f"a0-s{s}"] = r
    print(s, f"beta {R.beta:.2f} sigma {R.sigma:.2f} scale {r['logit_scale']:.3f} prev {r['L1_prev']:.3f} |",
          "M mean %.3f p99 %.3f max %.3f" % (r["M"]["mean"], r["M"]["p99"], r["M"]["max"]), "| L1only mean %.3f max %.3f" % (r["L1only"]["mean"], r["L1only"]["max"]),
          {k: round(v["max"], 2) for k, v in r["M"]["by_regime"].items()}, flush=True)
json.dump(out, open(ROOT / "results/explain/mech-ln-a0.json", "w"), indent=1)
