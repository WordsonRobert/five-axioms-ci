# explain/ amendments

## A1 (2026-12-23): training length for all ExplainNet models. Made AFTER the first E4/E5 look at M-S, and disclosed as such.
**Old (EXPLAIN_PREREG §1):** convergence rule final20 (every 500 steps from 5 000, tol 0.001, cap 30 000).
**New:** a fixed 60 000 steps for every model (M-S, M-A0, ablations). Monitoring NLL is recorded every 1 000 steps and never used to stop.
The checkpoint is the final step (§2 is otherwise unchanged).
**Evidence that forced it** (results/explain/gate-ms.json; monitoring NLL on 256 stream-4 docs):
- The rule stopped seeds 0–4 at 9 500, 13 000, 10 000, 5 000 and 11 500 steps.
- Final NLL was 1.0889 / 1.0868 / 1.0599 / 1.0983 / 1.0702, against Bayes 1.0372 and the bigram baseline 1.1521. Seed 0 had captured about 55% of
  the in-context gain, and seeds 2 and 4 were still falling at about 0.003 nats per 1 000 steps.
- The tolerance (0.001 over the last 20% of steps) is too loose for this model.

**Disclosure:** the first look also showed that the pre-registered M does not describe these checkpoints. For seed 0, mean ε = 1.03 against a mean
|centred logit| of 0.85. Layer 1 puts 31% of its mass on i−1 and 66% on same-token positions; layer 2 puts 42% on induction matches. The amendment is
justified by the NLL evidence alone; the mechanism finding is reported, not used to choose. The original checkpoints (ms-s*-20261223T0639*) are kept
and reported as "A0-rule checkpoints" in every table.
**Unchanged:** read-off formulas, gate, ε_target rule, H1–H3, success criterion, and the Tier-1 target (seed 0).

## FINDING X1 (2026-12-23): the pre-registered mechanism does not describe the M-S checkpoints. Not an amendment; it blocks Tier 1 as specified.
Data: results/explain/mech-ms.json (original rule) and mech-msA1.json (A1, 60k steps); 4 096 stream-6 contexts; ε = centred ℓ∞ logit error.
- **ε of the pre-registered M is about the size of the logits themselves**, in all 10 checkpoints: mean ε 0.61–1.07 against a mean |centred logit| of 0.81–0.88.
  Tier-1 target, A1 seed 0: mean ε 1.06, p99 2.74, max 3.69.
- **The error sits in layer 1.** It is not a previous-token head: mass on i−1 is 0.36 for seed 0 and 0.47–0.72 for the others; for seed 0, TV from an
  exact previous-token pattern is 0.64. Substituting the network's own layer-2 attention into M leaves ε at 0.91 for seed 0 and 0.68 for seed 2.
  Forcing layer 1 to be an exact previous-token head moves the network by 1.09 for seed 0.
- **There is no compact factorisation.** Keeping each layer's exact token–token and position–position score blocks, and dropping only the
  token×position cross terms, still gives ε 0.50–0.73 (both layers dropped) and 0.29–0.43 (layer 2 only).
- **Formation is partial and seed-dependent.** In-context gain is 60/77/83/82/69% of Bayes for A1 seeds 0–4. NLL plateaus by 15k–30k steps, and
  seed 1 has a late jump at ~28k. The cleaner the layer-1 previous-token head, the closer the network is to Bayes.

Consequence under the plan's rules: ε_target = 2 × adversarial max would be several logits, so MS.explained would be true but vacuous. The agent
treats proving a vacuous ε as passing a gate dishonestly (CLAUDE.md rule 8) and does not do it. Tier 1 L5–L9 on this target is BLOCKED pending the
author's choice of target or mechanism. Target-independent Lean (L2, L3; next L4 format, L10) continues.

## A2 (2026-12-23): change of target. The author chose "Change target" after FINDING X1. Written before any A2 training.
**Old:** Tier-1 target M-S = (K 4, T 32, d 16), constant lr; grid moves only on the underweighting gate (§3).
**New:** candidates in this fixed order, all ExplainNet (2 layers, 1 head, no LN, untied U), A0 data with α = 4, 16 384 docs, AdamW, peak lr 3e-3,
cosine decay to 0 over 60 000 steps with 1 000 warmup steps, batch 64, seeds 0–4, final checkpoint:
- C1 (K 3, T 64, d 16). Edelman et al. report clean statistical induction heads at 2–3 states with hidden dim 16.
- C2 (K 4, T 32, d 16) with lr decay: the M-S shape, testing whether decay alone completes formation.
- C3 (K 3, T 64, d 32).
- C4 (K 4, T 64, d 16).

**Acceptance of a candidate.** Every condition must hold in all 5 seeds. All are measured on the network, never on M or ε:
- (a) the §3 underweighting gate: w(N) below the Bayes weight in the two largest-N bins (C1/C3/C4 bins 5–9 and ≥ 10; C2 as §3);
- (b) layer-1 attention mass on i−1 ≥ 0.90, averaged over positions 1..T−1 on 512 stream-6 contexts;
- (c) in-context gain ≥ 0.90, i.e. (NLL_bigram − NLL)/(NLL_bigram − NLL_Bayes) on the 256 monitoring docs.

The first candidate in order that passes becomes the Tier-1 target, and its seed 0 is the target checkpoint. Candidates may train in parallel; the
order decides. If none passes, report it and stop for the author.

**Disclosure.** Condition (b) selects for circuit formation, which the plan presupposes. It is a property of the network, fixed in advance and applied
to every seed. ε, M and the read-off formulas (§4) are not looked at before acceptance and are unchanged.

## FINDING X2 (2026-12-23): no A2 candidate passes, so the pre-declared list is exhausted and the agent stops for the author (A2 rule).
results/explain/accept-A2-c1c2.json and accept-A2-c3c4.json. Layer-1 mass on i−1, by seed: C1 0.08–0.32, C2 0.12–0.75, C3 0.08–0.48, C4 0.11–0.34.
In-context gain: 0.64–0.85, 0.64–0.85, 0.65–0.87, 0.51–0.78. The underweighting gate passes in all 20 runs.
**Contrast:** the original A0 models (attn_only.Transformer with LayerNorm, d = 64, centre, independent data, converged) have layer-1 mass on i−1 of
0.87–0.94 in all 5 seeds: a clean previous-token head. The missing ingredient is LayerNorm, width, or both.
**Diagnostic X2 (exploratory, not a candidate):** ExplainNet without LN at the A0 shape (K 8, T 64, d 64), A0 recipe, seeds 0–1, to separate width from LN.

## A3 (2026-12-23): AUTHOR DECISION, target selection. Recorded under the author's name; the agent applies it.
- Option 3 (negative-result paper) rejected. The goal stays: Tier 1 fully proved on a real trained model. C1–C4 become an ablation in the paper.
- Target-independent Lean while the X2 check runs: L4 (cert format, checkCert, Cert.check_sound), L7 (weight closed form), the generic part of
  L12 (Hellinger transfer), and LayerNorm infrastructure (rational enclosures of 1/sqrt(v+eps) by square-and-compare; an LN perturbation bound).
- **Branch A** (X2 no-LN d64 K8 T64 forms the circuit in both seeds: prev ≥ 0.90, gain ≥ 0.90, underweighting): declare before training, in order,
  C5 no-LN K8 T64 d64; C6 no-LN K4 T32 d64; C7 no-LN K4 T32 d32. 5 seeds each, same gates; target = first all-pass, C5 preferred.
  Compose QK/OV into K×K, T×T, K×T exact rational tables.
- **Branch B** (X2 does not form the circuit): target = the original A0 models (LN, d64, K8, T64); prev-token gate amended to ≥ 0.85 for these.
  LN is added to M as read-off terms:
  - L1 LN as an exact K·T table;
  - L2 LN as a (x_{j−1}, x_j, j) table of mean and 1/sqrt(var+eps) intervals widened by the leak bound;
  - final LN by N_c regimes {0, 1, ≥2}, then R1/R2.
  w_M and H1–H3 include the LN scale.
- **Both branches:** seed 0 is the pre-declared target. After Tier 1 closes, replicate on seeds 1–4 and report every seed. If a branch fails E5 after
  R1–R2, or Lean is BLOCKED after R1–R5, switch branch; the negative write-up only if both fail.

## FINDING X3 / A3 branch taken: **Branch B**.
X2 (no-LN ExplainNet at K8 T64 d64, A0 recipe and convergence rule): layer-1 prev mass 0.519 and 0.505, in-context gain 0.681 and 0.663;
underweighting present (results/explain/check-X2.json). The circuit does not form without LayerNorm even at d = 64, while the LN A0 models form it
(0.87–0.94). LayerNorm is the cause.
**Target (pre-declared by A3: A0 model, seed 0):** results/indep-0-s0-20261222T120251 (attn_only.Transformer, pre-LN on each block plus a final LN,
no biases in qkv/o/head, LN affine). Copies of all five A0 seeds are in explain/checkpoints/a0-s{0..4}. The prev-token gate for these models is ≥ 0.85
(A3); seed 0 measures 0.867.

## A4 (2026-12-23): Branch B read-off for the LN target, plus evaluation domain. **Made after seeing ε on seed 0** (diagnostics below); disclosed.
Evidence: seed 0, 4 096 stream-6 contexts; scratch diagnostics reproduced by analysis/x_mech_ln.py.
1. **Domain fix (bug, not a science change).** Training feeds x[:, :-1], so the network has only ever seen positions 0..T−2 = 0..62; the logits at
   position 63 are never trained. All Branch-B evaluations and the Lean statement use contexts of length T_in = 63.
2. **Layer 1 = previous-token head (as pre-registered), with LN read off exactly.** h0 = E[b] + P[j]; R1[a,b,j] = h0(b,j) + LN1(h0(a,prev j))·OV1 (K²T
   table); G2 = LN2(R1).
   Error of the exact remainder on this layer 1: mean 0.070, p99 0.54, max 1.93; logit scale 1.88.
3. **Layer-2 score.** The §4 form β·[x_{j−1} = x_i] + p(i,j), applied to this score, gives mean 0.52 and max 3.0. The loss is localised to the key token x_j:
   conditioning on (x_i, x_{j−1}) gives 0.43, conditioning also on x_j gives 0.106, and a key-position-dependent token table gives 0.117. The key is LN2 of
   the prev-enriched residual, so its token content varies with j.
   **New read-off (R2):**
   - query_M(i) = q_tok[x_i] + q_pos[i], where q_tok[b] = mean_{a,i} Q2[a,b,i] − mean Q2 and q_pos[i] = mean_{a,b} Q2[a,b,i] (exact uniform marginals of the
     exact query table Q2 = G2·Wq2/√d);
   - key = the exact table K2[x_{prev j}, x_j, j] = G2·Wk2;
   - s_M(i,j) = query_M(i)·K2[x_{prev j}, x_j, j];
   - values Vt = G2·OV2; M = LNf(R1_i + Σ_j a_M(i,j) Vt_j)·U.
   β and p(i,j) are still reported (the §4 formulas applied to s_M). Seed 0: mean 0.119, p99 0.48, max 1.78. Alternatives measured and not taken:
   additive K×K/K³ token tables (0.31–0.73), and all main effects (0.48).
4. **Granularity (R3).** In seed 0, layer 1 is not a previous-token head at positions {57, 59, 60, 61, 62} (mass on i−1 below 0.8; it attends to fixed
   earlier positions). Those positions and queries attending to them carry the worst case: mean 0.29 and max 1.78 there, against mean 0.10 and max 1.25
   elsewhere. The rule for this set: positions whose layer-1 mass on i−1, averaged over stream-6 contexts, is below 0.8, computed per seed by the same rule.
   ε_target is a table: 2 × the adversarial maximum per (regime N_c ∈ {0, 1, ≥ 2}) × (position class: clean / non-prev). The Lean theorem is still
   a statement about all contexts and all positions.
5. Seeds 1–4 were not looked at for these choices. They are replicated with the same rules after Tier 1 closes on seed 0 (A3).

## A5 (2026-12-23): position classes by causal closure. **Post hoc** (after the E5 smoke run); disclosed.
E5 smoke (seed 0, 16 384 random contexts plus adversarial search with the A4 classes): hill climbing reaches 2.47 at "clean" position 58, with
L1-only error equal to M's (2.49) there. The cause is layer 2 at 58 reading keys at the broken position 57. Since layer 2 at i reads every key j ≤ i,
a non-prev position contaminates all later queries. The A4 rule (per-position mass < 0.8) misclassifies such positions.
**New rule:** position i is *clean* iff every j ≤ i has layer-1 mass on j−1 ≥ 0.8 (stream-6 average); otherwise it is *late*.
Seed 0: clean = 0..56, late = 57..62. ε_target = 2 × adversarial max per (regime × class), as in A4.
Also measured and not taken: a read-off pointer π(i) = argmax_j of the token-averaged layer-1 score (it differs from i−1 exactly at
57, 59, 60, 61, 62). The late-position error is unchanged (L1-only max 1.94 against 1.93), because attention there is diffuse.

## FINDING X4 (2026-12-23): on the A0 target, the mechanism holds on-distribution and breaks adversarially; the all-contexts theorem would be uninformative.
results/explain/e5-a0-s0.json (A4 M, A5 classes, T_in = 63; 10⁶ random contexts plus hill climbing and beam per cell). Mean |centred logit| 1.88.
| cell (regime, class) | random mean | random max | adversarial max | ε_target = 2×adv |
|---|---|---|---|---|
| 0 clean | 0.037 | 0.43 | 0.71 | 1.41 |
| 1 clean | 0.089 | 1.52 | 2.34 | 4.68 |
| ≥2 clean | 0.119 | 1.77 | 2.40 | 4.80 |
| 0 late | 0.119 | 0.60 | 0.75 | 1.49 |
| 1 late | 0.229 | 2.34 | 3.17 | 6.33 |
| ≥2 late | 0.271 | 2.88 | 3.51 | 7.03 |

**Cause.** Worst-case layer-1 leak per (x_{j−1}, x_j, j), with the other tokens adversarial, is 0.25–0.6 at clean positions; real contexts reach
0.68. The adversarial error is the same under M and under the exact-L1 substitution, so it comes from layer 1, not the layer-2 read-off.
**Certificate feasibility (R1).** A sound norm chain (leak → LN2 perturbation → score perturbation → softmax → LNf → U) is vacuous at the LN2 step:
leak × value spread reaches 5–9, against an LN2-input σ ≥ 0.34. More fundamentally, for regimes ≥ 1 ε_target exceeds the logit scale, so any proof
of the §5 statement there says nothing about the mechanism. No refinement of the certificate can go below the true adversarial maximum.
The agent does not present such a theorem as an explanation (CLAUDE.md rule 8). The A0 Tier-1 statement is BLOCKED(informativeness) at R1–R3.
R2 (read-off terms) cannot help, because the worst case is layer 1 leaving its role. R3 (finer granularity) was applied in A4/A5; the clean
cells remain uninformative. Next rung: R4.

## A6 (2026-12-23): R4 shrink along the grid for Branch B (LN). Declared before any R4 training.
Same architecture and recipe as A0 (attn_only.Transformer, LN, 2 layers, 1 head, 30k steps, final20 convergence), seeds 0–4, in this order
(d first, then T, then K; floor K 4, T 16, d 8):
S1 (8,64,32), S2 (8,64,16), S3 (8,32,32), S4 (8,32,16), S5 (8,16,16), S6 (4,32,16), S7 (4,16,16), S8 (4,16,8).
**Acceptance, all on the network or on the E5 protocol with the A4 M and A5 classes:**
- (a) all 5 seeds: layer-1 prev mass ≥ 0.85 and underweighting in the two largest-N bins;
- (b) informativeness on seed 0 (the target): the adversarial max in every *clean* cell is below half the mean |centred logit|, so ε_target is
  below the logit scale.
The first candidate in order passing (a) and (b) becomes the Tier-1 target; the target tables must also be kernel-sized (checked by the Python
twin, E7). If none passes, Tier 1 is BLOCKED after R1–R4, and per A3 the negative-result write-up becomes the paper, with all proved
target-independent theorems.

## FINDING X5 (2026-12-23): no R4 candidate passes A6(a). Branch B Tier 1 is BLOCKED after R1–R4 (R5).
results/explain/accept-A6-R4.json. Layer-1 prev mass by seed:
- S1 0.81–0.90 (2/5 pass); S2 0.75–0.95 (1/5, and seed 1 also fails underweighting); S3 0.81–0.94 (3/5); S4 0.77–0.97 (4/5);
- S5 0.50–0.90 (1/5); S6 0.52–0.97 (4/5); S7 0.49–0.90 (2/5); S8 0.33–0.43 (0/5).
Underweighting is present in 39 of the 40 runs.
Formation of a clean previous-token head is seed-dependent at every size; it fails at the floor (K 4, T 16, d 8).
Meanwhile E6 on the A0 target succeeds: E_M 0.889 / 0.911 / 0.896 / 0.917 / 0.902 for seeds 0–4 (results/explain/e6-a0.json).
At N ≥ 10, finite-β leakage (H1) carries the underweighting.

## A7 (2026-12-23): per A3, switch to Branch A. Declared before training.
Branch A candidates as A3 wrote them: C5 no-LN (K 8, T 64, d 64), C6 no-LN (4, 32, 64), C7 no-LN (4, 32, 32). ExplainNet with the A0 recipe and
convergence rule; 5 seeds each.
- Gates (A3 Branch A): all 5 seeds have prev ≥ 0.90, in-context gain ≥ 0.90, and underweighting.
- Informativeness (A6(b), added because it is the reason Branch B is blocked): on seed 0, the adversarial max in every clean cell is below half
  the logit scale.
C5 is the X2 shape (2 seeds already measured: prev 0.52/0.51). It is still trained with 5 seeds, as A3 lists it.
If no candidate passes, both branches have failed, and per A3 the negative-result write-up becomes the paper.

## FINDING X6 (2026-12-23): Branch A fails as well. Both branches have failed; per A3, the negative-result write-up becomes the paper.
results/explain/accept-A7.json. Layer-1 prev mass: C5 0.51–0.74, C6 0.08–0.72, C7 0.06–0.58. In-context gain 0.40–0.76. Underweighting in 15/15.
Across 63 trained runs (M-S, C1–C7, X2, S1–S8), no configuration forms a clean previous-token head in all five seeds. The only models that do
(A0, LN, d 64) explain their departure from Bayes (E_M 0.89–0.92) but break the mechanism adversarially (X4).

## A8 (2026-12-23): agent-decided addition to the write-up. Declared before computing it.
A kernel-checked all-contexts theorem about A0 seed 0's layer 1 (the part of the mechanism that is provable without vacuity):
for every context c ∈ [8]^63 and every position 1 ≤ i ≤ 62, layer-1 attention on i−1 is ≥ 1 − λ(c_{i−1}, c_i, i). λ is a certificate table
(rational upper bounds on the worst-case leak, computed by the Python twin), checked in the kernel by `decide +kernel` through the L4 interval
library, the LN enclosures and the L2 exp bounds. Real-number semantics, with LN eps = 1/100000 and √d = 8. This is reported as what it is: a
partial, layer-1 mechanism theorem, not Tier 1.

### A8.1 (checker refactor, before any instance proof)
The generic statement `l1_leak_sound` gained the hypothesis `hc : D.chkCols = true`, and hints became lists (`ul/ql/kl`, column hints
`qC/kC`, row sums `xs`). Reason: kernel cost (rebuilding hint vectors with `List.ofFn` inside every dot product was about 30× the arithmetic).
The semantics (`L1W.attn`, `L1Data.θ`) and the conclusion are unchanged. The new hypotheses are all checker booleans that are discharged
by `decide +kernel`. Instance data: `lean/FiveAxioms/A8/Data.lean`, generated by `analysis/x_a8_gen.py` from checkpoint sha256
77669cdb…3227. The table summary is in `results/explain/a8-cert.json`: λ ≤ 0.05 for 38.4%, λ ≤ 0.1 for 63.5%, λ ≤ 0.2 for 85.5% of clean
(prev, token, position) triples (positions 1–56); 8.2% of all triples are trivial (λ = 1).

### FINDING X7 (E5 seed replication, A3 seed protocol)
E5 on A0 seeds 1–4 (same script, same budgets): the maximum adversarial ε at clean positions is 2.58 / 2.98 / 2.59 / 2.29, against logit scale
1.87 / 1.85 / 1.80 / 1.94; the random 10⁶-context mean is 0.103 / 0.109 / 0.100 / 0.106. Seed 0 (2.40, 1.88, 0.119) is typical. X4 is not a
seed-0 artefact.

### AUTHOR DECISION A9 (round 6; decided by the author, recorded on their instruction)
Hard limits, decision rules and the escalation ladder are unchanged.
1. **Reframe.** Not a negative-result paper. Working title: "Proof-carrying interpretability of a trained transformer: what can be certified,
   and why it departs from Bayes". Contributions: (i) A8, an all-contexts theorem about the real checkpoint; (ii) M explains 89–92% of the
   departure from Bayes on 5 seeds, driven by H1, with L10 as the class-level theorem; (iii) uniform faithfulness fails (X4/X7); (iv) circuit
   formation is fragile (82 runs; only A0 forms it in all seeds). Rewrite `paper/explain.tex` after step 3.
2. Kernel-check A8 on seeds 1–4 (same generator and checker, one Main per seed, ≤ 3 parallel processes). Python-only replication no longer suffices.
3. **Tier 1′, context-dependent ε**, pre-registered in `explain/PREREG_A9.md` before any computation: GO/NO-GO from an exact-integer twin;
   the Lean table only if GO; generic theorems and the pointwise and averaged Hellinger transfer in either case.
4. Update FINAL_REPORT and the paper, regenerate every number, bundle. Stop when steps 2–4 are DONE or BLOCKED.

### FINDING X8 (A9 Tier 1′ GO/NO-GO: **NO-GO**)
Run as pre-registered in `explain/PREREG_A9.md`: 10^5 A0 seed-0 documents (stream 6), exact-integer twin `fiveax/explain/eps_cell.py`,
driver `analysis/x_a9_tier1.py`, output `results/explain/a9-tier1-s0.json`. A 5000-document debug run of the same code preceded the decision
run; the method was not changed after it.
- **Twin.** All four (method, variant) pairs, N/B × φ/φ′, give epsHat at the trivial cap (≈ 12) in every cell. Criterion-1 coverage is 0.
  There are 0 soundness violations. The selected pair, N/φ, fails both criteria.
- **Where the chain breaks.** The structural score error of the read-off is small: dQ·K2 ∈ [−0.47, 0.38] for a typical query, matching
  float [−0.39, 0.28]. The bound fails at LN2. Layer-1 value outputs differ by about 13 in norm, so even λ = 0.011 gives an LN2
  perturbation of 0.55 (median over tuples 5.3), and the score uncertainty η is about 10. The attention-difference term then saturates.
  This is X4's diagnosis, now quantified per cell.
- **No sound method could pass** (oracle reference `analysis/x_a9_oracle.py`, `results/explain/a9-oracle-s0.json`; any sound epsHat is at
  least the observed error):
  - Criterion 2 fails for the *true* errors. With Δ_true = 0.134 the band width is 0.047, against S(net) = 0.0069 (S(M) = 0.0068).
  - Criterion 1: 82.7% (φ) and 86.1% (φ′) of clean pairs lie in cells whose observed maximum error exceeds 0.5. A sound table can cover
    at most 17% (φ) or 14% (φ′), not the required 70%.
  - On distribution the mechanism is close: 99.9% of clean pairs have a true error ≤ 0.5 and 95% ≤ 0.25. φ-cells pool every context with
    the same (count, class, leak), including adversarial ones (observed cell maxima up to 1.36).
- **Consequence per A9:** no Lean table. The generic theorems are kept and proved: the averaged Hellinger transfer and the norm-chain
  composition.

### AUTHOR DECISION A10 (decided by the author, recorded on their instruction): complete the A0 circuit (layer 2 + output path)
The author supplied a plan ("Finishing the A0 Circuit: … How to Certify It in Lean") and instructed that it be implemented properly. It
supersedes nothing in A9; A9 step 2 (seeds 1–4 kernel builds) continues in parallel.
- The plan's targets are adopted as L2-B (layer-2 scores), L2-C (logits conditional on L2-B) and L2-W (probability-weighted faithfulness).
- Pre-registration: `explain/PREREG_L2.md`, committed before any computation, hash in `explain/HASHES`.
- Recorded deviations from the plan, with reasons:
  - **D3(iii).** M already applies the final LN, so D3(iii) was replaced by a linear-readout comparison.
  - **Comparator.** Comparator registration is BLOCKED(amendment): protected files are involved, see X-REG.
  - **LN-free fine-tune.** Not run.

### FINDING X9 (A10 L2-C GO/NO-GO: **NO-GO**, decided by a soundness lower bound)
- **Rule.** PREREG_L2 GO criterion (1): cells with ε̂ ≤ 0.5 must hold ≥ 80% of clean pairs, on 10⁵ stream-7 documents, seed 0. A sound
  ε̂(cell) is at least the observed maximum error in that cell.
- **Result.** On the decision stream, 83.7% of clean pairs lie in L2 φ-cells whose observed maximum exceeds 0.5
  (`results/explain/l2-oracle-s0-stream7.json`; 78.5% on diagnostic stream 8). So **every** sound table, the pre-registered twin's
  included, covers at most 16.3% < 80%. Criterion (1) fails, and L2-C is NO-GO.
- **Deviation (logged).** The full L2-C twin (Vertex-Softmax/Dinkelbach on L2-B intervals) was not built, because its coverage could only
  be lower. As supporting evidence, L2-B's own per-pair score intervals already have median half-width 1.37.
- **Cause, from D2/D3.** The failing cells are dominated by layer-2 read-off error: replacing the network's layer-2 attention by M's
  removes 75–79% of random error, while the layer-1 clamp removes only 11–22%. Inside a φ-cell the adversary exploits token-level read-off
  error that the cell does not resolve.
- **L2-W (feasibility, twin-only).** Any sound δ for "ε ≤ 0.5 at every clean position" at φ granularity is at least the mass of the failing
  cells: δ ≥ 0.84 per pair (L2 φ) and δ ≥ 0.83 (A9 φ, X8). Prefix cylinders finer than φ would need L2-C-type bounds over the remaining
  completions, and these are not below 0.5. So δ ≤ 0.1 is unreachable, and L2-W is **not formalised**; the prereg also requires L2-C GO.
- **A10.1 item 3.** The S-clean share on stream 7 (tokens only) is 0.73 for seed 0 (0.59–0.77 across seeds), below the 0.8 threshold.
  L2-W was not prioritised.

### FINDING X10 (A10 L2-B cost: N = 56 BLOCKED(cost); shrink to N = 30)
- The addendum-G re-pilot ("2.8 CPU-h, GO") was wrong. Its row-30 run was a silent cgroup OOM kill: the probe sampled the `lake`
  wrapper's RSS and did not check the exit code. It is **retracted**.
- Exit-code-checked probes give about 21 ms per pair (25 ms used conservatively) and about 3–5 MB of kernel memory per pair within one
  theorem (`results/explain/l2b-pilot.json`, `repilot_corrected`).
- At those rates N = 56 needs about 54 CPU-h, above the 30 CPU-h abort, and both pre-registered redesigns were already used. So
  `FrozenX.a0_l2b` is **BLOCKED(cost)** and AMENDED-PENDING.
- The A10 ladder's "shrink" rung allows the largest N with an estimate ≤ 20 CPU-h, which is **N = 30**. This is AMENDMENT-REQUEST L2B-N
  (`state/DECISIONS.md`); `FrozenX.a0_l2b_30` was declared before its proof.
- Implementation only, method unchanged: theorems are split to fit memory, query-box hints are verified per atom, and `chkQM` is
  assembled from pieces. See `explain/L2B_DESIGN.md` addenda H and I.

### AUTHOR DECISION FC (2026-12-24; decided by the author, recorded on their instruction): Phase FC
- The author uploaded the FC plan v2 and agent prompt (`explain/FC_PLAN.md`, `explain/FC_PROMPT.md`; v1 is `explain/FC_PLAN_v1.md`) with
  "Keep the constant monitoring on all runs and apply the plan da".
- The pre-registration is `explain/FC_PREREG.md` (FC0). It was written before any FC computation.
- Standing constraint from the author, the same day: "Do NOT push to any public repository. Keep everything local/private until I say
  otherwise." External compute is therefore queued as human actions (`state/HUMAN_ACTIONS.md`) and never done by the agent.

### FC-A1 (author authorisation via the FC prompt): AMENDMENT L2B-N lifted
- Quoted from FC_PROMPT.md: "AMENDMENT L2B-N: lift the self-imposed 30 CPU-h cap. Total external kernel compute for L2-B N=56 ≤ 150 CPU-h."
- `FrozenX.a0_l2b` at N = 56 (BLOCKED(cost), X10) is re-opened as task CX3 under this cap. `a0_l2b_30` stands as proved or being proved,
  and is not withdrawn.

### FC-A0 (deviations from plan v2 fixed in FC0, before any FC computation; details in FC_PREREG §3–§4)
1. **Table cap.** The plan's cap (0.25 × 38,272 parameters = 9,568 entries) is below the A8 λ table (4,032) plus one more per-atom
   table, so its own R0 design is infeasible. The frozen cap is 258,048 entries, the size of one of M's three atom tables. DL(E), DL(M) and
   DL(weights) are reported side by side.
2. **M′₃.** The plan's version (soft partial match plus sink pseudo-count) has no fit-free definition for this model. It is replaced by
   M′₁ with the full atom-keyed layer-2 query.
3. **Error metric.** The plan's "‖net − M‖∞" is read as the centred ℓ∞ gap used throughout X4–X9.
4. **Position range.** FC-T1 is scoped to the certified range `1 ≤ i ≤ I*`, with I* = 30, or 56 if CX3 is CI-checked before look 1.

### AMENDMENT-REQUEST FC-A2: the FC2 float/rational agreement criterion
- **Original (FC_PREREG §5):** "float and outward-rounded rational E agree within 1e-9 relative". Status of the original: AMENDED (FC-A2 approved, 2026-12-24).
- **What was seen first:** the agent built both twins on 64 diagnostic contexts per seed (stream 8) before writing this.
- **Results:**
  - The rational twin (outward-rounded 80-bit intervals, all tails certified by interval Cholesky) has 0 violations.
  - The float E never exceeds the rational upper end, and the rational E is at most 4.3e-9 wide relative.
  - The original criterion fails: max relative gap 7.2e-8 (s0) and 3.0e-6 (s1).
- **Why the original fails:** it cannot hold for any float64 twin. At tiny E (≈ 6e-4), E is a difference of two quantities near 0.065. At
  near-vacuous E (> 100, σ_x lower bound ≈ 1e-4), it is a quotient by a tiny denominator. Float64 rounding (≈ 1e-16 × the condition
  number) shows there as > 1e-9 relative error. Neither regime touches an ε-decision.
- **Minimal fix (proposed):**
  1. All DECISION statistics (FC8) use the rational upper end, not the float E. The float twin is only for diagnostics speed.
  2. The agreement gate becomes:
     - (a) the rational twin is certified;
     - (b) 0 decision flips at ε ∈ {0.5, 0.75} between float and rational;
     - (c) |E_float − E_rat| ≤ 1e-8 · max(E_rat, ε) on pairs with E_rat ≤ 2ε.
- **Measured under the fix:** (a) yes; (b) 0 / 0 flips on both seeds; (c) 2.34e-9 (s0) and 2.39e-9 (s1).
- **Direction:** a numerical-tolerance change. The scientific gates are unchanged: soundness (0 violations) and coverage ≥ 0.85.
- **Status:** APPROVED by the author (2026-12-24). The original numbers stay reported. Author's words:
  "FC-A2, the relaxed float/exact agreement check: approve. The original "agree within 1e-9" test is impossible in 64-bit arithmetic when E is tiny or huge. Those cases never affect whether E ≤ 0.5, and the decision runs use the exact version anyway. The original numbers stay on record."

### FC-A3 (author decision, 2026-12-24): M′₂'s query correction is computed from the weights by an explicit rule
- **Author's words:** "Decision: redefine M′₂ so its rank-16 correction is COMPUTED from the weights by an explicit rule, as a post-freeze amendment (next free FC-A label), before any decision look."
- **Rule:** `Er(a, b, i) = (Q2(a, b, i) − q_tok[b] − q_pos[i]) V Vᵀ`.
  - `Q2`, `q_tok` and `q_pos` are the weight-derived read-off objects `L2W.Q2`, `L2W.qtok` and `L2W.qpos`.
  - `V` (64 × 16, dyadic) is the one stored object: the top-16 right singular vectors of the float `Q2 − q_tok − q_pos` grid, unchanged from FC3.
  - Lean: `L3W.qM2`, `sM2`, `hM2`, `mech2Logits` in `lean/FiveAxioms/FCDefs.lean`.
  - Twin: `twin_iv.Tables(..., Vp=V)`, which encloses `q_tok`, `q_pos` and `Er` in intervals from the weights.
- **Bit-for-bit check: NOT equal.** The recomputed float correction differs from the frozen stored table in 248,737 of 258,048 entries (s0) and 254,053 (s1). The largest difference is 5.1e-16 (s0) and 8.2e-16 (s1), at the scale of float rounding.
  - The exact rule is irrational, through LN2's √, so no stored table could match it.
  - The FC3 twin had also treated the stored float `q_tok + q_pos` as exact, while Lean defines them from the weights. The amendment removes that mismatch too.
- **Rebuilt and rerun, on diagnostics stream 8 only.** No DECISION stream was drawn; `results/decision_ledger.jsonl` does not exist.

  | check (s0 / s1) | FC3-frozen M′₂ | FC-A3 M′₂ |
  |---|---|---|
  | rational twin certified (4 certificates) | yes / yes | yes / yes |
  | rational violations, 64 contexts | 0 / 0 | 0 / 0 |
  | rational coverage at 0.5, 64 contexts | 0.896823 / 0.910523 | 0.896823 / 0.910523 |
  | FC-A2 (b) flips at 0.5 and 0.75 | 0 / 0 | 0 / 0 |
  | FC-A2 (c) agreement for E ≤ 1 | 2.34e-9 / 2.39e-9 | 2.40e-9 / 2.43e-9 |
  | DSL vs twin, max relative | 2.2e-11 / 4.5e-10 | 5.4e-11 / 8.6e-10 |
  | float violations, 1.12M pairs | 0 / 0 | 0 / 0 |
  | float coverage at 0.5, I* = 56 | 0.891574 / 0.896159 | 0.891574 / 0.896159 |
  | float coverage at 0.5, I* = 30 | 0.963558 / 0.931817 | 0.963558 / 0.931817 |

  Every decision-relevant number is identical to 6 digits. Only rounding-level agreement figures move.
- **Mechanism size:** 9.50 Mbit stored → 2.06 Mbit. That is all 38,272 weights (1.95 Mbit), plus the 64 × 16 projection (0.11 Mbit), plus the rule (2,320 bits of Lean source).
- **E itself (`dsl.py`) is unchanged.** Its tables are rebuilt from the rule-defined mechanism, which affects `nEt2` at the 1e-16 level.
- **Status:** APPLIED (author decision). FC_DEF_E.md is updated.

### AMENDMENT-REQUEST FC-A4: Lean statement shape of FC-T5 (FC-T1 for the DECISION rung M′₂)
- **Original:** FC_PREREG §2, "FC-T5: FC-T1 with M replaced by the rung's mechanism (§4)". It has no Lean shape, and `X.FCStmt` (FC0) names M's logits (`L3W.mechLogits`).
- **Proposed:**
  - `X.FC5Stmt θ V E imax`: `∀ c i, 1 ≤ i ≤ imax → ∀ y, |cgap(netLogits θ c i, mech2Logits θ V c i)_y| ≤ E c i`;
  - its margin corollary `X.FC5MarginStmt`.
  - Both are in `lean/FiveAxioms/FCDefs.lean`. The review sheet is `explain/FC_T5_REVIEW.md`.
- **Direction:** a new statement (same strength as FC-T1, about a different mechanism). FC-T1 about M is kept and not weakened. It stays a stated target, and the FC oracle already showed that no box-style E can cover 0.85 for M.
- **Status:** APPROVED by the author (2026-12-24), with conditions. Author's words: "FC-A4 approved: register the FC5Stmt / FC5MarginStmt shapes as defined in FCDefs.lean. Conditions for the per-seed instances: 1. Register INSTANCE theorems (e.g. fc5_s0 : FC5Stmt θ_s V_s E_s I*), with E_s the frozen FC-DEF-E Lean evaluator and V_s the stored projection, both in protected, hash-pinned files. Not the shape alone. 2. Add one explicit line to the review sheet confirming: (a) the PyTorch attention projections have no biases, or Lean includes them; (b) the 1/√d score scaling is applied identically in snet and inside Q2/qM2. 3. Before any registration, produce a side-by-side Lean ↔ PyTorch definition table for netLogits (embeddings, LN eps and affine, causal mask, scaling, residual adds, final LN, unembedding) and send it to me with the model's Python file."
  - Condition 2 is done (review sheet §3b).
  - Condition 3: the table is in `explain/FC_NET_TABLE.md`, sent with `fiveax/models/attn_only.py`.
  - Condition 1: registration waits for the E_s Lean evaluator and the V_s data files (FC6). Nothing is registered yet.
