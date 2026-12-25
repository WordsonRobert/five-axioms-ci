"""A8: what the certified leak table guarantees on corpus contexts vs the model's actual layer-1 prev attention (A0 seed 0)."""
import json
from pathlib import Path
import numpy as np, torch, yaml
from fiveax.data import universe
from fiveax.explain import mech_ln
from fiveax.models.attn_only import Transformer
ROOT = Path(__file__).resolve().parents[1]; T = 63
dd = ROOT / "explain/checkpoints/a0-s0"; c = yaml.safe_load(open(dd / "config.yaml")); u = universe.UniverseConfig(**c["universe"])
m = Transformer(u.vocab, d=64, layers=2, heads=1, max_len=u.T); m.load_state_dict(torch.load(dd / "final.pt")); m.eval()
C = json.load(open(ROOT / "results/explain/a8-cert.json")); lam = np.array(C["lam"])          # [a, b, i]
X = universe.corpus(u, 4096, stream=6)[0][:, :T]; _, A, _ = mech_ln.net_forward(m, X)
cert, act = [], []
for i in range(1, T):
    cert.append(1 - lam[X[:, i - 1], X[:, i], i]); act.append(A[0][:, i, i - 1])
cert = np.stack(cert, 1); act = np.stack(act, 1)          # [n, 62] positions 1..62
assert (act >= cert - 1e-9).all()
res = {}
for name, sl in (("clean_1_56", slice(0, 56)), ("all_1_62", slice(0, 62))):
    cc, aa = cert[:, sl], act[:, sl]
    res[name] = dict(mean_certified=float(cc.mean()), mean_actual=float(aa.mean()), frac_cert_ge_0_9=float((cc >= 0.9).mean()),
                     frac_cert_ge_0_95=float((cc >= 0.95).mean()), frac_cert_ge_0_8=float((cc >= 0.8).mean()),
                     mean_gap=float((aa - cc).mean()))
json.dump(res, open(ROOT / "results/explain/a8-coverage.json", "w"), indent=1); print(json.dumps(res, indent=1))
