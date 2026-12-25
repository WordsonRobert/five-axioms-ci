"""E-F: run every PLAN.md test through fiveax.stats.plan. Default: DRY RUN on development data (never a result; output labelled).
H1-H3 use the dev runs (attn only on CPU) with m_bayes from the staged plan; H4 uses the E-D pilot; H5-H9 use E-C if present, else skipped.
usage: e_f.py [--final]   (--final refuses: held-out results do not exist)"""
import json, sys
import numpy as np, yaml
from r3_common import bayes_for, preds, runs
from fiveax.data import universe
from fiveax.stats import plan

if "--final" in sys.argv:
    sys.exit("refusing: --final needs the registered held-out runs (after prereg-v1)")
M_BAYES = 3.0   # PLACEHOLDER for the dry run: the author sets m_bayes (FINAL_CPU_REPORT, ratification list)
out: dict = {"label": "DRY RUN on development data. Not a test result.", "m_bayes_placeholder": M_BAYES}
ds = runs("dev"); u = universe.UniverseConfig(**yaml.safe_load(open(ds[0] + "/config.yaml"))["universe"])
E = universe.corpus(u, 1024, stream=5)[0]; P = preds(ds, E, "final.pt"); B = bayes_for(u, E)
out["H1_attn"] = plan.h_bayes_margin(P, B, M_BAYES); ps = {"H1_attn": out["H1_attn"]["p"]}
try:
    d = json.load(open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_d.json")); out["H4"] = plan.h4_loo([r["d_th"] for r in d["rows"]], [r["d_net"] for r in d["rows"]])
    out["H4_coverage"] = plan.coverage([-r["cert"] for r in d["rows"]], [r["cert"] for r in d["rows"]], [r["w_change"] for r in d["rows"]])
    ps["H4"] = out["H4"]["p"]
except FileNotFoundError:
    out["H4"] = "skipped: e_d.json absent"
try:
    c = json.load(open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_c.json"))
    out["H5"] = plan.h_slope(c["log_inv_sigma"], c["t1"], +1); ps["H5"] = out["H5"]["p"]
    out["H5_ratio"] = plan.ratio_error(c["t1"], c["t2"], c["g1"], c["g2"])
except (FileNotFoundError, KeyError):
    out["H5"] = "skipped: e_c.json absent"
out["H9"] = "skipped: needs held-out conditions alpha_1, T_128"
out["H12"] = "skipped: needs the registered LOO arm (two distributions)"
out["holm"] = plan.family(ps)
print(json.dumps(out, indent=1, default=float)); json.dump(out, open(str(__import__("pathlib").Path(__file__).resolve().parents[1]) + "/results/calibration/e_f-DRYRUN.json", "w"), indent=1, default=float)
