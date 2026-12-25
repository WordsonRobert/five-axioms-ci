# FC-DEF-E and the DECISION rung (frozen at FC3, before any DECISION look; mechanism amended by FC-A3)

Frozen on diagnostics only. Stream 8 and seeds 0/1 were used. No DECISION stream has been drawn, and `results/decision_ledger.jsonl` does not exist.

## Rung
- **M′₂** (FC_PREREG §4, R2): the network's exact layer 1, the read-off query `q_tok[x_i] + q_pos[i]` plus a rank-16 truncation of `E_str = Q2 − q_tok − q_pos`, and exact layer-2 keys, values, LN_f and unembedding.
- **Why this rung:** it is the first rung of the pre-declared ladder that reaches 0.85 on diagnostics.
  - R0 reached 0.009 and R1 0.018.
  - M′₁ was skipped because the oracle caps it at 0.672.
  - M′₃ was also computed, as a reference only (0.903 / 0.909). It is not the DECISION rung.

## Definition
- **The bound:** `E(c, i)` is the upper end of the interval that `fiveax.fc.dsl.E_dsl` returns.
- **Run conditions:** `FC_IV_LONG=1` (x87 80-bit outward-rounded intervals).
- **Inputs:**
  - tables from `fiveax.fc.dsl_tables.build`;
  - M′₂'s own intermediates from `fiveax.fc.dsl_tables.mech_iv` (layer-1 attention, LN2 σ, layer-2 score row and attention row, LN_f σ, logits).
- **Rank-16 frames and tail constants:** these are the float SVD factors and certified op-norm tails that `fiveax.fc.twin_iv.Tables` builds (cert_A, cert_V, cert_1, cert_orth all true on seeds 0 and 1).
- **Tables:** point values (dyadic rationals) with one certified radius per table.
- **Statistics:** DECISION statistics use this rational upper end, under FC-A2.

| file | sha256 |
|---|---|
| fiveax/fc/dsl.py | 540a49db86b7e38145da9e136058e91b9926b6c02d054eea310e4a5b6437f91f |
| fiveax/fc/dsl_tables.py | 40bad254598b7b5ae5538fdc215c383d8e065992069c8ebbb16d71ba75beb9e0 |
| fiveax/fc/twin_iv.py | 00b2a5c73d2728c616ffc018645c2fcd19cd9f1871b4bd574183e207525a415d |
| fiveax/fc/iv.py | 7f0dcdd184c2d2955c65a71a6876001094eb616436b34d761eefe50c35833268 |

## DSL compliance (FC_PREREG §3)
- **No length-64 operation of E's own.**
  - Projections of M′₂'s layer-2 input onto the 88 frame directions come from (token, position) tables `H_f`, `V_f`, mixed by M′₂'s own layer-1 attention (`h1proj`).
  - `dsl.py` contains no matrix product. `tests/unit/test_fc_dsl.py` checks this.
- **Ops:** worst pair (i = 62), standalone, 168,104 ≤ 254,016 (`dsl.ops_pair`).
- **Tables:** 173,880 entries ≤ 258,048, plus 79 scalars.
- **Agreement with the FC2 interval twin:** 64 contexts per seed.
  - Maximum relative difference: 2.2e-11 (s0) and 4.5e-10 (s1).
  - Decision flips at 0.5 and 0.75: 0.
  - Violations: 0.

## Description lengths (bits, rationals at numerator + denominator bit length; seed 0 / seed 1)
| object | entries | bits |
|---|---|---|
| DL(E): tables + scalars + `dsl.py` source | 173,959 | 18,520,814 / 18,498,911 (source 62,400; 136,560 with iv.py and the vertex/LP helpers) |
| DL(M′₂) | 104,192 | 9,499,275 / 9,500,103 |
| DL(M′₃) | 292,160 | 29,895,004 / 29,933,933 |
| DL(M), read-off tables | 779,328 | 82,499,679 / 82,352,683 |
| DL(weights) | 38,272 | 1,952,060 / 1,945,573 |
| forward-pass evaluator source | | 9,928 |

**E plus M′₂ is about 14 times larger than the weights.** E is therefore not a compression of the network, and no claim that it is will be made (FC_PREREG §3). Its explanatory content is structural:
- every table entry is keyed by atom, (token, position) or rank-16 factor;
- E's per-pair work involves no 64-wide operation;
- E's cost is counted against the mechanism's own tables.

## Ladder on stream 8 (20,000 documents per seed; `results/explain/fc3-dl-s*.json`, `fc3-pareto.json`, `fc3-pareto.png`)
| rung | I* | coverage P[E ≤ 0.5] s0 / s1 | coverage at 0.75 | median E | mean min(E, 2) |
|---|---|---|---|---|---|
| M′₂ | 30 | 0.9636 / 0.9318 | 0.9758 / 0.9523 | 0.037 / 0.046 | 0.106 / 0.158 |
| M′₂ | 56 | 0.8916 / 0.8962 | 0.9221 / 0.9255 | 0.065 / 0.064 | 0.224 / 0.218 |
| M′₃ | 30 | 0.9669 / 0.9395 | 0.9778 / 0.9571 | 0.027 / 0.033 | 0.094 / 0.139 |
| M′₃ | 56 | 0.9035 / 0.9090 | 0.9303 / 0.9344 | 0.050 / 0.047 | 0.199 / 0.191 |

The coverage figures come from the float twin, which agrees with the rational twin with 0 decision flips (FC2). I* is not chosen here: FC_PREREG §1 fixes it at 56 if `a0_l2b_56` is CI-checked before look 1 is drawn, and at 30 otherwise.

## Three numbers reported separately (author request, 2026-12-24; `analysis/fc3_cost.py` → `results/explain/fc3-cost.json`)
The table above lumps the explanation and the proof certificate together. They are different objects:

| | what it is | size (seed 0 / seed 1) |
|---|---|---|
| (1) Mechanism DL(M′₂) | The explanation. The network's own layer 1 (previous-token head, certified separately by A8), the read-off query q_tok + q_pos, a rank-16 query correction, and exact layer-2 keys, values and readout. | 104,192 entries, 9.50 Mbit (weights: 38,272 entries, 1.95 Mbit) |
| (2) Certificate | E's evaluation tables and scalars. They are the proof's data, not the explanation. | 173,959 rationals, 18.46 / 18.44 Mbit (plus 62,400 bits of evaluator source) |
| (3) Proof cost vs brute force | Brute force checks every prefix x₀…x_i, i ≤ I*, with a forward pass of the network and of M′₂ (6.45 M ops each context). The certificate costs at most 2.3e8 ops to build and check, counted generously. | I* = 56: 10^58.3 vs 10^8.4, **ratio 10^50.0**. I* = 30: 10^34.9 vs 10^8.4, **ratio 10^26.5** |

- **(3) is the compact-proofs measure** (brute-force verification vs certificate). It applies to FC-T1: one symbolic soundness lemma (FC5) plus kernel-checked tables (FC6), with no context enumerated. FC-T2 (coverage ≥ 0.80) is a sampled statistical claim and is outside this comparison.
- **(1) as frozen is not smaller than the weights.**
  - 6.1 Mbit of the 9.5 Mbit is the stored rank-16 factor table (4,032 × 16 float64 entries).
  - The rest is the network weights M′₂ reuses (all except W_Q of layer 2) plus q_tok and q_pos.
  - The stored-bits number is the one reported.
  - A smaller M′₂ would have to derive the rank-16 correction from the weights instead of storing it. That would change the frozen mechanism, so it is not done without an author decision.

## Amended by FC-A3 (2026-12-24, before any DECISION look)
- **The rung is now the rule-defined M′₂.**
  - `q_tok`, `q_pos` and `Er = (Q2 − q_tok − q_pos) V Vᵀ` are computed from the weights (Lean `L3W.qM2`).
  - `V` (64 × 16) is the only stored object.
  - The twin runs with `Tables(..., Vp=V)` (`FC_ER_RANK=16` in the analysis scripts).
- **E (`dsl.py`) is unchanged.** Its tables are rebuilt from the amended mechanism.
- **Results:** old vs new, side by side, are in AMENDMENTS FC-A3. Every decision-relevant number is identical to 6 digits.

| file (FC-A3) | sha256 |
|---|---|
| fiveax/fc/dsl.py | 540a49db86b7e38145da9e136058e91b9926b6c02d054eea310e4a5b6437f91f |
| fiveax/fc/dsl_tables.py | 75d6f9c09d74f64335b44ef011d5be98a663ef9c06ea38e9220d69e04105e55b |
| fiveax/fc/twin_iv.py | a84fdd12cb366bbc37b412fa907319df5dd4394058927bdc7b7b9de09c60cae8 |
| fiveax/fc/iv.py | 7f0dcdd184c2d2955c65a71a6876001094eb616436b34d761eefe50c35833268 |
| lean/FiveAxioms/FCDefs.lean | 6c2b6e0113a0615b386f8887b3a535605e0ca417270d1e36fe862ac420bb0335 |

**Three numbers (FC-A3 mechanism), seed 0 / seed 1:**
1. Mechanism: 2,064,815 / 2,058,407 bits. That is the weights (1,952,060 / 1,945,573), plus the rule (2,320), plus the 64 × 16 projection (110,435 / 110,514).
2. Certificate: 173,959 rationals, 18,458,341 / 18,436,591 bits.
3. Proof cost vs brute force: ratio 10^50.0 at I* = 56 and 10^26.5 at I* = 30.

The rank Pareto (descriptive) is in `results/explain/fc3-rank-pareto.{json,png}`.
