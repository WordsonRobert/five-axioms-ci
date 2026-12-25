"""Write paper/generated/numbers.tex: every number in the paper, as \\fx{key}, from results/ and the Lean gates. Missing inputs become \\fxMISSING."""
import json, re, subprocess
import numpy as np
from pathlib import Path

R = Path(__file__).resolve().parents[1]; C = R / "results/calibration"; out: dict[str, str] = {}


def j(name):
    p = C / name
    return json.load(open(p)) if p.exists() else None


def f(x, d=4):
    return f"{x:.{d}f}"


def ci(t, d=4, sign=False):
    s = "+" if sign else ""
    return f"{t[0]:{s}.{d}f} ({t[1]:{s}.{d}f} to {t[2]:{s}.{d}f})"


a = j("e_a_decomposition.json")
if a:
    A = a["order A (shared data first)"]; B = a["order B (under-training first)"]; tot = A["total"][0]
    out |= dict(sTotal=ci(A["total"]), sShared=ci(A["shared_data"]), sSharedB=ci(B["shared_data"]), sUnder=ci(A["under_training"]),
                sResid=ci(A["residual"]), shResid=f"{100 * A['residual'][0] / tot:.0f}\\%", shUnder=f"{100 * A['under_training'][0] / tot:.0f}\\%",
                shShared=f"{100 * A['shared_data'][0] / tot:.0f}\\%", noiseConv=f(a["half_seed_H2"]["indep/conv"]),
                ratioConv=f"{A['residual'][0] / a['half_seed_H2']['indep/conv']:.1f}", nllGap=f"{a['nll_eval']['indep/conv'] - a['nll_bayes']:.3f}",
                stepsMin=str(min(min(v) for v in a["final_steps"].values())), stepsMax=str(max(max(v) for v in a["final_steps"].values())))
b = j("e_b-dev.json")
if b:
    out |= dict(eVeight=ci(b["V8"]["E"], 2, True), eVnine=ci(b["V9"]["E"], 2, True), eVseven=ci(b["V7"]["E"], 2, True), sBayesDev=ci(b["S_bayes"]),
                eminRule=f"{b['V8']['E'][1] / 2:+.2f}")
e = j("e_e.json")
if e:
    out |= dict(eWurgCentre=ci(e["centre"]["E_wurgaft"], 2, True), eWurgDev=ci(e["dev"]["E_wurgaft"], 2, True),
                wurgAlpha=f(e["theta"]["alpha_w"], 3), wurgBeta=f(e["theta"]["beta"], 3), wurgGamma=f"{e['theta']['gamma']:.3g}",
                wurgWeightDev=f"{max(e['dev']['weights_M']):.3g}", wurgHMG=f(e["centre"]["H2_M_vs_G"], 3),
                wurgOracleW=f"{max(o[1] for o in e['dev']['oracle']):.2f}")
d = j("e_d.json")
if d:
    h = d["h4"]
    out |= dict(looN=str(d["n"]), looRho=f(h["rho"], 2), looP=f"{h['p']:.2g}", looSlope=f(h["slope"], 2),
                looSlopeCI=f"{h['slope_ci'][0]:.2f} to {h['slope_ci'][1]:.2f}", looCov=f"{d['cert_coverage']}/{d['n']}", looTight=f"{d['tightness_median']:.3g}",
                looRatio=f"{float(np.median([r['d_net'] / r['d_th'] for r in d['rows']])):.0f}", looNet=f"{d['net_mean']:.4f}", looTh=f"{d['th_mean']:.5f}")
cc = j("e_c.json")
if cc:
    pp = cc.get("paper", {})
    out |= dict(ecSlopeTwo=f"{pp['ecSlopeTwo']:.0f}", ecRtwoTwo=f"{pp['ecRtwoTwo']:.2f}", ecCensored=str(pp["ecCensored"]),
                ecTone=f"{min(r['t1'] for r in cc['rows'])}", ecToneMax=f"{max(r['t1'] for r in cc['rows'])}")
audit = subprocess.run(["grep", "-c", "theorem", str(R / "lean/WIP/Challenge2.lean")], capture_output=True, text=True).stdout.strip()
nB1 = len(json.load(open(R / "lean/comparator.json"))["theorem_names"])
out |= dict(nBone=str(nB1), nRfour=audit, nVariants="10")

# ---- Locking-In (explain/) numbers: keys start with x ----
XR = R / "results/explain"
W = {0: "Zero", 1: "One", 2: "Two", 3: "Three", 4: "Four", 5: "Five", 6: "Six", 7: "Seven", 8: "Eight"}


def xj(name):
    q = XR / name
    return json.load(open(q)) if q.exists() else None


e5 = xj("e5-a0-s0.json")
if e5:
    for reg, rn in ((0, "Zero"), (1, "One"), (2, "Two")):
        for pos, pn in (("clean", "Clean"), ("late", "Late")):
            cell = f"{reg}|{pos}"
            out[f"xRandMean{rn}{pn}"] = f(e5["random"]["cells"][cell]["mean"], 3)
            out[f"xRandMax{rn}{pn}"] = f(e5["random"]["cells"][cell]["max"], 2)
            out[f"xAdv{rn}{pn}"] = f(e5["cells"][cell]["adv_max"], 2)
    out["xRandN"] = f"{e5['random']['n']:,}".replace(",", "{,}")
for sd in range(5):
    e5s = xj(f"e5-a0-s{sd}.json")
    if e5s:
        out[f"xAdvMaxCleanSeed{W[sd]}"] = f(max(e5s["cells"][f"{r}|clean"]["adv_max"] for r in (0, 1, 2)), 2)
        out[f"xRandMeanSeed{W[sd]}"] = f(e5s["random"]["mean"], 3)
_rm = [xj(f"e5-a0-s{sd}.json") for sd in range(5)]
if all(_rm):
    out["xRandMeanSeedMin"] = f(min(r["random"]["mean"] for r in _rm), 3)
    out["xRandMeanSeedMax"] = f(max(r["random"]["mean"] for r in _rm), 3)
    _am = [max(r["cells"][f"{g}|clean"]["adv_max"] for g in (0, 1, 2)) for r in _rm]
    out["xAdvMaxCleanSeedMin"] = f(min(_am), 2); out["xAdvMaxCleanSeedMax"] = f(max(_am), 2)
mlna = xj("mech-ln-a0.json")
if mlna:
    out["xLogitScale"] = f(mlna["a0-s0"]["logit_scale"], 2)
e6 = xj("e6-a0.json")
if e6:
    for sd in range(5):
        k = f"a0-s{sd}"
        if k in e6:
            out[f"xEM{W[sd]}"] = f(e6[k]["E_M"], 3)
    dec = e6["a0-s0"]["decomposition"]["10"]
    out |= dict(xWnet=f(dec["w_net"], 3), xWM=f(dec["w_M"], 3), xWbayes=f(dec["w_bayes"], 3), xHone=f"{dec['H1']:+.3f}",
                xHthree=f"{dec['H3']:+.3f}", xHtwo=f"{dec['H2']:+.3f}")


def prevgain(fname, keys=None):
    dd = xj(fname)
    if not dd:
        return None
    rows = []
    cands = dd["candidates"] if "candidates" in dd else dd
    for c, v in cands.items():
        for r in v["rows"]:
            rows.append((r.get("L1_prev", r.get("prev")), r.get("gain")))
    return rows


abl = {"A2": "accept-A2-c1c2.json", "AtwoB": "accept-A2-c3c4.json", "X": "check-X2.json", "Aseven": "accept-A7.json", "Asix": "accept-A6-R4.json"}
allrows, noln = [], []
for tag, fn in abl.items():
    rr = prevgain(fn)
    if rr:
        allrows += rr
        if tag != "Asix":
            noln += rr
if noln:
    out |= dict(xNoLNRuns=str(len(noln)), xNoLNPrevMin=f(min(a for a, _ in noln), 2), xNoLNPrevMax=f(max(a for a, _ in noln), 2),
                xNoLNGainMin=f(min(g for _, g in noln if g is not None), 2), xNoLNGainMax=f(max(g for _, g in noln if g is not None), 2))
r4 = xj("accept-A6-R4.json")
if r4:
    out["xRFourRuns"] = str(sum(len(v["rows"]) for v in r4.values()))
    out["xRFourBestSeeds"] = str(max(sum(r["prev"] >= 0.85 for r in v["rows"]) for v in r4.values()))
a8 = xj("a8-cert.json")
if a8:
    out |= dict(xLamFive=f"{100 * a8['frac_le']['0.05']:.0f}\\%", xLamTen=f"{100 * a8['frac_le']['0.1']:.0f}\\%",
                xLamTwenty=f"{100 * a8['frac_le']['0.2']:.0f}\\%", xLamTriv=f"{100 * a8['frac_trivial']:.1f}\\%",
                xLamMean=f(a8["mean_lam_clean"], 3), xCkptSha=a8["checkpoint_sha256"][:12])
    for sd in range(1, 5):
        a = xj(f"a8-cert-s{sd}.json")
        if a:
            out[f"xLamMeanSeed{W[sd]}"] = f(a["mean_lam_clean"], 3)
cov = xj("a8-coverage.json")
if cov:
    cl = cov["clean_1_56"]
    out |= dict(xCertMean=f(cl["mean_certified"], 3), xActMean=f(cl["mean_actual"], 3), xCertNine=f"{100 * cl['frac_cert_ge_0_9']:.0f}\\%",
                xCertEight=f"{100 * cl['frac_cert_ge_0_8']:.0f}\\%")
if noln and r4 and e6:
    out["xTotalRuns"] = str(len(noln) + sum(len(v["rows"]) for v in r4.values()) + sum(f"a0-s{sd}" in e6 for sd in range(5)))
_root = (R / "lean/FiveAxioms.lean").read_text()   # a seed counts as kernel-checked only once its Check module is in the built root
out["xNSeedsKernel"] = str(("import FiveAxioms.A8.Check" in _root) + sum(f"import FiveAxioms.A8.S{sd}.Check" in _root for sd in range(1, 5)))
t1 = xj("a9-tier1-s0.json")
if t1:
    sel = t1["pairs"][t1["selected"]]
    out |= dict(xTierNDocs=f"{t1['ndocs']:,}".replace(",", "{,}"), xTierCovHalf=f"{100 * sel['coverage']['le50']:.0f}\\%",
                xTierCovMaxAll=f"{100 * max(v['coverage']['le100'] for v in t1['pairs'].values()):.0f}\\%",
                xTierViol=str(sum(v["violations"] for v in t1["pairs"].values())), xTierEpsMin=f(min(min(x for r in v["table"] for c in r for x in c if x > 0) for v in t1["pairs"].values()), 1),
                xTierSnet=f(t1["S_net"], 4), xTierSM=f(t1["S_M"], 4), xTierDeltaTrue=f(t1["delta_true"], 3), xTierBandTrue=f(t1["delta_true_band_width"], 3),
                xTierGo="GO" if t1["GO"] else "NO-GO")
orc = xj("a9-oracle-s0.json")
if orc:
    out |= dict(xOrcShare=f"{100 * orc['clean_share_in_cells_with_obs_max_gt_0_5']:.0f}\\%", xOrcSharePrime=f"{100 * orc['phip_clean_share_in_cells_with_obs_max_gt_0_5']:.0f}\\%",
                xOrcCovHalf=f"{100 * orc['true_cov_clean']['0.5']:.1f}\\%", xOrcCovQuarter=f"{100 * orc['true_cov_clean']['0.25']:.0f}\\%",
                xOrcCellMax=f(max(x for r in orc["cell_max"] for x in (r[0])), 2))
# ---- A10 layer 2 (L2-B scores, L2-C logits, L2-W) ----
pc = lambda x, d=0: f"{100 * x:.{d}f}\\%"
cb = xj("l2b-cert-s0.json")
if cb:
    out |= dict(xLtwoBRandPairs=f"{cb['random']['n_pairs']:.3g}".replace("e+0", "\\cdot10^{") + "}", xLtwoBAdvPairs=f"{cb['adversarial']['n_pairs']:,}".replace(",", "{,}"),
                xLtwoBViol=str(cb["random"]["violations"] + cb["adversarial"]["violations"] + cb["hill"]["violations"]),
                xLtwoBMargin=f(-max(cb["random"]["max_excess"], cb["adversarial"]["max_excess"], cb["hill"]["max_excess"]), 3))
bu = xj("l2b-budget-s0.json")
if bu:
    st, mt = bu["strata"], bu["matched"]
    out |= dict(xBudSClean=pc(st["S_clean"]["share"]), xBudPairMedAll=f(st["all"]["pair_bound_q"][1], 2),
                xBudPairMedClean=f(st["S_clean"]["pair_bound_q"][1], 2), xBudPairMedBroken=f(st["S_broken"]["pair_bound_q"][1], 2),
                xBudCellMedClean=f(st["S_clean"]["cell_bound_q"][1], 2), xBudCellMedBroken=f(st["S_broken"]["cell_bound_q"][1], 2),
                xBudTrueClean=f(st["S_clean"]["true_err_q"][1], 2), xBudTrueBroken=f(st["S_broken"]["true_err_q"][1], 2),
                xBudMaxClean=f(st["S_clean"]["true_err_q"][2], 2), xBudMaxBroken=f(st["S_broken"]["true_err_q"][2], 2),
                xBudMatchedMed=f(mt["matched"]["pair_bound_q"][1], 2), xBudUnmatchedMed=f(mt["unmatched"]["pair_bound_q"][1], 2),
                xBudLeOne=pc(st["all"]["frac_pair_bound_le_1"]))
oc = xj("l2-oracle-s0-stream7.json")
if oc:
    out |= dict(xLtwoCShare=pc(oc["share_clean_pairs_in_cells_obsmax_gt_0_5"], 1), xLtwoCMaxCov=pc(oc["max_coverage_any_sound_table"], 1),
                xSCleanStreamSeven=f(oc["S_clean_share"], 2))
d3 = xj("l2-d3-s0.json")
if d3:
    out |= dict(xDThreeAttnRand=pc(d3["removal_rand"]["i_attn2_from_M"]), xDThreeClampRand=pc(d3["removal_rand"]["ii_clamp_layer1"]))
kr = xj("l2b-kernel.json")
out["xLtwoBKernelN"] = str(kr["N"]) if (kr and "import FiveAxioms.L2B.Check" in _root) else "none"
if kr:
    out |= dict(xLtwoBTheorems=f"{kr['kernel_theorems']:,}".replace(",", "{,}"), xLtwoBCpuH=f(kr["cpu_hours"], 1),
                xLtwoBPairsN=f"{kr['pairs']:,}".replace(",", "{,}"))
g6 = subprocess.run(["grep", "-c", "^theorem", str(R / "lean/FiveAxioms/Explain.lean")], capture_output=True, text=True).stdout.strip()
out["xNThmExplain"] = g6
lines = ["% GENERATED by analysis/paper_numbers.py. Do not edit."]
for k, v in sorted(out.items()):
    assert re.fullmatch(r"[A-Za-z]+", k), k
    lines.append(f"\\expandafter\\def\\csname fx@{k}\\endcsname{{{v}}}")
(R / "paper/generated").mkdir(parents=True, exist_ok=True); (R / "paper/generated/numbers.tex").write_text("\n".join(lines) + "\n")
print(len(out), "numbers")
