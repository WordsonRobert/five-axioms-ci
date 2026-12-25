"""FC3 addendum: report three numbers separately (author request 2026-12-24):
(1) the mechanism's description length, (2) the certificate's size, (3) the proof's cost against brute-force verification.
Reads results/explain/fc3-dl-s{0,1}.json. Op counts are analytic and generous (upper estimates); every interval op is counted as 4.
-> results/explain/fc3-cost.json"""
import json, math
from pathlib import Path
XR = Path(__file__).resolve().parent.parent / "results" / "explain"
K, T, d, R = 8, 63, 64, 16
NA, NQ = K * K * T, K * T                                    # atoms, (token, position) keys
out = {}
for s in (0, 1):
    D = json.load(open(XR / f"fc3-dl-s{s}.json"))
    pt = D["DL_E"]["per_table"]
    out[f"s{s}"] = dict(
        mechanism_DL_bits=D["DL_mech"]["M2"]["bits"], mechanism_entries=D["DL_mech"]["M2"]["entries"],
        weights_DL_bits=D["DL_weights"]["bits"], weights_entries=D["DL_weights"]["entries"],
        certificate_entries=D["DL_E"]["tables"]["entries"] + D["DL_E"]["scalars"]["entries"],
        certificate_bits=D["DL_E"]["tables"]["bits"] + D["DL_E"]["scalars"]["bits"], evaluator_src_bits=D["DL_E"]["evaluator_src_bits"])
    fr = XR / f"fc3-dl-s{s}-r16.json"
    if fr.exists():                                       # FC-A3 mechanism: all weights + rule + stored 64 x 16 projection
        Dr = json.load(open(fr)); src = Path(__file__).resolve().parent.parent / "lean/FiveAxioms/FCDefs.lean"
        txt = src.read_text(); rule = txt[txt.index("noncomputable def qM2"):txt.index("/-- M′₂'s layer-2 score")]
        out[f"s{s}"].update(mechanism_FCA3_entries=Dr["DL_mech"]["M2rule"]["entries"], mechanism_FCA3_bits=Dr["DL_mech"]["M2rule"]["bits"],
                            projection_bits=Dr["DL_mech"]["M2rule_projection_only"]["bits"], rule_src_bits=8 * len(rule.encode()),
                            mechanism_FCA3_total_bits=Dr["DL_mech"]["M2rule"]["bits"] + 8 * len(rule.encode()),
                            certificate_FCA3_entries=Dr["DL_E"]["tables"]["entries"] + Dr["DL_E"]["scalars"]["entries"],
                            certificate_FCA3_bits=Dr["DL_E"]["tables"]["bits"] + Dr["DL_E"]["scalars"]["bits"])
# forward pass of net and of M'2 on one length-T context (scalar ops, generous)
per_pos = 2 * (4 * d * d + 2 * T * d + 10 * d) + 2 * d * K   # two layers (q,k,v,o + attention + LN) and unembedding
fwd = 2 * T * per_pos                                         # net and mechanism
# certificate construction + kernel check (tables and op-norm certificates), x4 for interval arithmetic
cert_ops = 4 * (NQ * (3 * d * d + 20 * d)                      # h0, LN1, v1 per (token, position)
                + 2 * NQ * 88 * d                              # H_f, V_f projections (88 frame directions)
                + NA * (6 * d + R * d + 2 * d * d + 4 * d)     # R1, LN, nRa, q(R1), Wk tail, norms
                + NQ * (R * d + 4 * d)                         # psi1, nv1
                + 3 * (4 * d ** 3 + d ** 3))                   # three op-norm certificates (products + Cholesky)
bf = {}
for Ist in (30, 56):
    prefixes = sum(K ** (i + 1) for i in range(1, Ist + 1))   # the output at position i depends only on x_0..x_i
    bf[f"I{Ist}"] = dict(prefixes_log10=math.log10(prefixes), brute_force_ops_log10=math.log10(prefixes * fwd),
                         certificate_ops_log10=math.log10(cert_ops), ratio_log10=math.log10(prefixes * fwd / cert_ops))
out.update(forward_ops_per_context=fwd, certificate_ops_upper=cert_ops, brute_force=bf,
           note=("FC-T1 (forall c, i <= I*) is proved by one symbolic lemma (FC5) plus kernel-checked tables (FC6). No context is "
                 "enumerated, so its cost is the certificate cost. FC-T2 (coverage) is a sampled statistical claim and is not part of "
                 "this comparison."))
json.dump(out, open(XR / "fc3-cost.json", "w"), indent=1); print(json.dumps(out, indent=1))
