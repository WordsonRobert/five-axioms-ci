"""A10 D2 (Shapley path expansion) and D3 (swap tests), PREREG_L2. usage: x_l2_d23.py SEED {d2|d3}"""
import itertools, json, sys
import numpy as np
from x_l2_common import *

seed, which = int(sys.argv[1]), sys.argv[2]; C = load(seed); T = C.T
adv = json.load(open(XR / f"l2-adv-s{seed}.json")); XA = np.array(adv["contexts"]); PA = np.array(adv["positions"])
XR_ = universe.corpus(C.u, 10_000, stream=8)[0][:, :T]


def pick(e, pos):
    return e[np.arange(len(e)), pos] if pos is not None else e[:, C.clean]


def run(x, pos):
    F, M = fwd(C, x), mparts(C, x); err = eps(F["logits"], M["logits"]); res = {}
    if which == "d2":
        src = dict(h1=(M["R1"], F["h1"]), V=(M["Vt"], F["V2"]), A=(M["aM"], F["a2"]))
        pl = list(src); val = {}
        for S in itertools.chain.from_iterable(itertools.combinations(pl, r) for r in range(4)):
            z = readout(C, *(src[p][p in S] for p in pl)); val[frozenset(S)] = eps(z, M["logits"])
        for p in pl:
            phi = 0
            for order in itertools.permutations(pl):
                before = frozenset(order[:order.index(p)]); phi = phi + val[before | {p}] - val[before]
            res["shap_" + p] = pick(phi / 6, pos)
        sfM = lnz(M["R1"] + M["aM"] @ M["Vt"], *C.w.ln[2])[1]
        h2 = F["h2"]; frozen = ((h2 - h2.mean(-1, keepdims=True)) / sfM[..., None] * C.w.ln[2][0] + C.w.ln[2][1]) @ C.w.U
        res["finalLN_term"] = pick(eps(F["logits"], frozen), pos)
    else:
        res["i_attn2_from_M"] = pick(eps(fwd(C, x, attn2=M["aM"])["logits"], M["logits"]), pos)
        res["ii_clamp_layer1"] = pick(eps(fwd(C, x, clamp1=True)["logits"], M["logits"]), pos)
        h = M["R1"] + M["aM"] @ M["Vt"]; sd = lnz(M["R1"], *C.w.ln[2])[1]      # (iii) linear readout: LN_f scale frozen at the direct path's sigma
        lin = ((h - h.mean(-1, keepdims=True)) / sd[..., None] * C.w.ln[2][0] + C.w.ln[2][1]) @ C.w.U
        res["iii_Mlin_vs_M"] = pick(eps(lin, M["logits"]), pos); res["iii_net_vs_Mlin"] = pick(eps(F["logits"], lin), pos)
    res["err"] = pick(err, pos)
    return res


A = run(XA, PA)
Rr = [run(XR_[s:s + 500], None) for s in range(0, len(XR_), 500)]; Rr = {k: np.concatenate([r[k].ravel() for r in Rr]) for k in Rr[0]}
out = dict(seed=seed, adv={k: float(v.mean()) for k, v in A.items()}, rand={k: float(v.mean()) for k, v in Rr.items()})
if which == "d2":
    out["shares_adv"] = {k: out["adv"][k] / out["adv"]["err"] for k in out["adv"] if k.startswith("shap_")}
    out["shares_rand"] = {k: out["rand"][k] / out["rand"]["err"] for k in out["rand"] if k.startswith("shap_")}
    out["H_A3_share_adv"] = float((A["finalLN_term"] / A["err"]).mean()); out["H_A3_real"] = out["H_A3_share_adv"] >= 0.5
else:
    out["removal_adv"] = {k: 1 - out["adv"][k] / out["adv"]["err"] for k in ("i_attn2_from_M", "ii_clamp_layer1")}
    out["removal_rand"] = {k: 1 - out["rand"][k] / out["rand"]["err"] for k in ("i_attn2_from_M", "ii_clamp_layer1")}
    out["H_A4_real"] = out["removal_adv"]["i_attn2_from_M"] >= 0.5; out["H_A1_support_clamp"] = out["removal_adv"]["ii_clamp_layer1"] >= 0.5
json.dump(out, open(XR / f"l2-{which}-s{seed}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ("adv", "rand")} | {"adv": {k: round(v, 3) for k, v in out["adv"].items()}, "rand": {k: round(v, 3) for k, v in out["rand"].items()}}))
