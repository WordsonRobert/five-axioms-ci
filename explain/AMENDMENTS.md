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

### FC-PUBLIC-1 (2026-12-25): public record of the FC history before DECISION look 1 (HA-009)
- Published by the author as a GitHub Release of the public repository:
  https://github.com/WordsonRobert/five-axioms/releases/tag/fc-history-2026-12-25 (tag on 8064f3d, the public `main`).
- Asset `fc-history-8691f9e.bundle`, 23,236,834 bytes, SHA-256 `ac4dfe185b5fd87d4adc9447155ed00b1603ab54d50e3a97dea616e483546c32`;
  server-side upload time (Last-Modified of the release asset) **2026-12-25 16:26:37 UTC**.
- Contents: the exact local history after 8064f3d through HEAD **`8691f9e8d6e5db9b157e728b2d734c5654ae8422`**, including the FC0
  pre-registration commit **`2f7b392ec00b742aaf5bc0c5c2e25aa8a79f5c0f`** (DECISION seeds h_k, FC_PREREG §5).
- Verified by the agent (2026-12-25 16:32 UTC): the asset downloaded from the release has the SHA-256 above; the same bundle
  fetched into a fresh clone of the public repository contains 2f7b392 and 8691f9e (checked before upload, identical bytes).
- Why a bundle: commit 81b905a (before FC0) holds a 234,877,040-byte log, above GitHub's 100 MiB file limit; rewriting
  history would change the FC0 SHA. No DECISION sample had been drawn (no `results/decision_ledger.jsonl`).

### FC-ISTAR-1 (2026-12-25): author's I* rule for DECISION look 1 (decision (b))
- Rule, quoted from the author: "if the l2b56-kernel CI run CI-checks a0_l2b_56, look 1 uses I* = 56; if it fails, I* = 30."
- The run is WordsonRobert/five-axioms-ci, workflow l2b56-kernel, run #1 (snapshot bf6746a of 8691f9e), dispatched about 16:31 UTC.
- "CI-checked" means: the assemble job builds FiveAxioms.L2B.Main56 and prints only [propext, Classical.choice, Quot.sound]
  for FiveAxioms.L2B.K56.a0_l2b_56. Runner-built oleans are not trusted, so this is not a gold kernel check.
- Outcome: PENDING. It is appended here when the run finishes and before any DECISION sample is drawn.

### FC-PIN-2 (2026-12-25): pin the full generic dependency closure of E_s before look 1 (HA-011)
- Applied under explicit author authorisation.
- The transitive local import closure of FC/T0/EDef and FC/T1/EDef has 82 files. 55 were already protected; the other 27 were
  added to tools/gates/protected.txt as exact paths:
  FCDefs, Explain, FC/{Box, Core, EAlg, EChk, EFwd, EIv, ESc, GAlg, GChk, GSem, Glue, HSem, Iv, LNf, LP, MatL, OpNorm,
  PChk, RChk, Score, TabChk, Tail, VChk, VRow, VSem}.lean.
- The only external dependency is Mathlib, which is pinned by the protected lake-manifest.json and lean-toolchain.
- The files were made read-only and the hashes refreshed: FROZEN.sha256 went from 318 to 345 files (G1 OK).
- FC-ISTAR-1 outcome (2026-12-25 18:33 UTC): run #1 CI-checked a0_l2b_56.
  - The assemble job built FiveAxioms.L2B.Main56.
  - axioms.txt lists only [propext, Classical.choice, Quot.sound] for FiveAxioms.L2B.K56.a0_l2b_56.
  - All 597 kernel modules exited 0 with none rebuilt at assembly.
  - The 581 source hashes match the local tree.
  - Evidence: results/explain/ci/l2b56-run1/.
  - **Per the author's rule, look 1 uses I* = 56.** No DECISION sample has been drawn.

### FC-LOOK1-PLAN (2026-12-25): how DECISION look 1 is run, written before any look-1 sample is drawn
- **Author's instruction**, quoted: "GO for look 1. Run it exactly as pre-registered in FC_PREREG, no deviations."
  - Parameters as stated by the author: k = 1, h_1 = SHA-256(FC0 ‖ "FC-look" ‖ 1), I* = 56 (FC-ISTAR-1), α₁ = 0.01, design seeds 0 and 1, n = 10,000 pairs per seed.
  - GO iff the Clopper–Pearson lower bound is > 0.80 on both seeds.
  - "Coverage uses the frozen E via e_mirror.py."
  - "Do NOT draw the look-1 sample until I confirm the push."
- **E for coverage.** The Lean evaluator E_s (FC/T<s>/EDef.lean, pinned; the bound FC-T1 certifies) through its exact transliteration
  fiveax/fc/e_mirror.py, per the author. dsl.py is not used for the DECISION.
- **Readings of FC_PREREG §5.** None of these is a choice among outcomes; each was fixed and recorded before the draw.
  - (a) The position draw is `default_rng(int(h_1[8:24], 16) + seed).choice(clean, size=10000)`. The same numbers come from a
    per-document `integers` or `choice` loop (checked with numpy 2.5.5, tests/test_fc_look.py). At I* = 56, clean = {1, …, 56} for
    seeds 0 and 1.
  - (b) Documents are `universe.corpus(cfg, 10000, stream = 1_000_000 + int(h_1[:8], 16))`. The universe config is identical for
    seeds 0–4, so the documents are the same for every seed.
  - (c) The sample hash in the ledger is the SHA-256 of canonical JSON {look, seed, stream, istar, pos, tokens}.
  - (d) The ledger receives an I* entry before the first draw, then a draw entry per seed before any E is evaluated. A rerun of
    identical code on an identical sample (sample hash checked) is logged as a "rerun" entry. A different sample is refused.
  - (e) Covered means E ≤ 1/2, compared exactly as rationals. The lower bound is the exact one-sided Clopper–Pearson bound
    `beta.ppf(α, k, n − k + 1)`, and GO needs it strictly above 0.80.
  - (f) Reported, but not part of the GO rule:
    - violations, where err = max_y |cgap(net, M′₂)_y| in float64 (M′₂ with the stored V_s, matching analysis/fc2_m2.py
      exactly), compared with float(E) with no tolerance;
    - the fallback rate (E = Bfb).
  - (g) FC7 audit, "64 contexts per seed, picked by h_1": documents 0 … 63 of the look-1 stream, which is determined by h_1. The
    same 64 documents are used for both seeds, at all positions 1 … 56. "Equals twin E exactly as rationals" means equality with
    e_mirror, the exact transliteration of the Lean evaluator. This is the FC6 design (DECISIONS 2026-12-24); differences from
    dsl.py are reported separately as diagnostics.
- **Engineering before the look.** None of it changes E or any pinned file, and all of it was tested on DIAGNOSTICS stream 8 only.
  - The FC7 generator assumed Epos ≠ none. On stream 8, about 30% of contexts have a position in 1 … 56 where E falls back
    to Bfb, almost always because `0 < Q.sxl.lo` fails.
  - Added `FC/KFwdN.lean` (`Es_of_none`, standard axioms) and the fallback branch in analysis/fc7_ctx.py, which proves
    `posOKm … = false` with `decide +kernel`.
  - Split the readout maximum `t_max` into 8 per-token kernel decisions (`t_G0` … `t_G7`) joined by `max'_image_congr`
    (KFwdN.lean). As one decision, chunks at positions 52–56 peaked at 14 GB and were killed on the 15 GB container; split,
    the peak is 7.1 GB. Same statement, same kernel check.
  - Added the look-k context source (`--look k --doc d`).
  - Added the CI pipeline .github/workflows/fc7-audit.yml (analysis/fc7_ci.{py,sh}). It has a `diag` mode, a stream-8 dry run
    that must pass before look 1.
- **Order after the author confirms the push:**
  1. the coverage draw and evaluation (analysis/fc_look.py --look 1 --seeds 0 1, local);
  2. the author dispatches fc7-audit in mode look1 on five-axioms-ci;
  3. the agent reads the results branch.
  No pinned file changes until the verdict.

### FC-LOOK1-PLAN approval and addition (author, recorded 2026-12-26T04:52:21Z)
- **Author's message**, quoted: "FC-LOOK1-PLAN readings approved as written, with one addition (record it before the draw):
  violations are not part of GO, but any unexplained violation (true error > E) is a blocking integrity failure. Stop, report it,
  re-check near-boundary cases in exact arithmetic, and do not start seeds 2–4 or claim soundness until I've reviewed it."
- **Ordering, stated plainly.** The agent drew the look-1 sample on the push confirmation alone, before this message arrived:
  - ledger "istar" entry at 2026-12-26T04:50:04Z;
  - seed-0 draw entry at 04:50:08Z, sample sha256 46ebdc3c…;
  - the seed-1 draw had not yet happened.
  So the addition is recorded after the seed-0 draw. It is recorded before any E result: at 2026-12-26T04:52:21Z seed 0 was still evaluating, and
  no coverage, violation or fallback figure had been computed or printed. The rule does not depend on the sample.
- **Rule in force from now on.** Any violation counts, whatever its size, unless it is explained. When there is one:
  1. stop and report it to the author;
  2. re-check the case in exact arithmetic: rational E against the true error computed with exact or interval arithmetic,
     with float64 not trusted near the boundary;
  3. do not start seeds 2–4 and do not claim soundness until the author has reviewed it.
  GO is unchanged: the CP lower bound > 0.80 on seeds 0 and 1.
- **Also from the author:** if the diag run fails, fixes are allowed only to proof/CI tooling, never to E, dsl.py, e_mirror.py,
  any statement or any pinned file. Each fix is logged, tested on stream 8 only, and needs the author's OK before the look1
  dispatch.

## FC-LOOK1-CONF-INPUTS (2026-12-26): per-seed inputs for the seeds 2–4 confirmation
**Author's approval (verbatim):** "Approved: generate W2.lean–W4.lean with the committed analysis/fc6_weights.py, unmodified. Conditions: Record the script's hash and each generated W file's SHA-256 in AMENDMENTS and the ledger before computing any seed 2–4 E. The exact-vs-checkpoint check must pass for every weight; if any fails, stop and report. Reuse seed 2's already-drawn sample (logged as a rerun); do not redraw it. Draw seeds 3 and 4 exactly as pre-registered. If any other per-seed input is missing, the same rule applies: regenerate it only with an already-committed, unmodified script from that seed's checkpoint, hash it before use, and log it. Anything that needs a code change: stop and ask."

**Generation**
- Code: unmodified analysis/fc6_weights.py at HEAD 38080ba (last changed in 158822b).
- Script hashes:
  - analysis/fc6_weights.py: sha256 52413efbee0b0cbe0b0539876fe2605aca0213ab00ee962e00f94f6861de1535;
  - analysis/fc2_m2.py (exec'd by it): sha256 d140833aec5ace1fcd4a6b4e4605aa622c17e4b0184f2709a2dd510e79a7e179.
- Generated files:
  - lean/FiveAxioms/FC/W2.lean: sha256 811555660a2156765a9dbaa8dbb6dde18fd8f60636025c8acf3222ee0ab860e3;
  - lean/FiveAxioms/FC/W3.lean: sha256 ffde150977a2875008d720c54f8e8316c898b905cc402dd654eec2b52ed83c64;
  - lean/FiveAxioms/FC/W4.lean: sha256 52b89a4cdfe30341e7cc7cf99500d18e5a8756e167e22d21006dff96886187c9.

**Checks**
- Script check: passed for every seed ("existing Lean data equals the checkpoint export (seed s)"). Each emitted value is asserted to be an exact dyadic integer at its scale.
- Independent check: `e_mirror.load_theta(s)` was parsed back and compared, as exact rationals, with the checkpoint floats. All fields matched for s = 2, 3, 4: Wv, Wo, Wv2, Wo2, Wq2, Wk2, g2, b2, E, Wq, Wk.

**Remaining gap: stop and ask**
- The mirror also needs each seed's certified table directory, lean/FiveAxioms/FC/T{s}/ (EDef, the frames and the table files). Only T0 and T1 exist.
- The committed generator analysis/fc6_htab.py cannot run for s ≥ 2 without a code change, for two reasons:
  - `FROZEN_MAXR = {0: …, 1: …}[SEED]` is a hard-coded per-seed constant taken from results/explain/fc3-dsl-s{s}-r16.json, which exists only for seeds 0 and 1;
  - `SX = 38 if SEED == 0 else 36` hard-codes the layer-1 scale.
- No seed 2–4 E has been computed.
- **Detail found after recording:** the A8 layer-1 scale sx differs by seed. It is 38, 36, 35, 35 and 36 for seeds 0 to 4. So `SX = 38 if SEED == 0 else 36` would be wrong for seeds 2 and 3. Making fc6_htab.py read SX and FROZEN_MAXR from the seed's own data is a code change, so it is not done.
- **Status:** pending the author's decision.

## FC-CI-SPLIT (2026-12-26): split CI build for the FC7 audit and the confirmation certificates (CI tooling only)
**Author's approval (verbatim):** "CI split: approved (CI-only, as pre-authorised). Write it into the workflow and CI scripts, log it in AMENDMENTS, and give me the bundle, push commands and dispatch steps for a new diag run. Also: Measure fc7's local cost now, and split it the same way if any job could come within ~2 h of the 350-min limit. Over-split rather than lose another 6 h. Fix packaging: assemble and the results branch must never copy committed logs. Start from empty directories. If any stage produced no evidence, fail loudly and say so in the summary. Dispatch order stays: diag passes → I OK → look1 with prep_run_id."

**Why**
- Diag run 51899173393 lost both fc6 jobs after 5 h 35 m and 5 h 44 m. Each built a seed's whole FC6 tree (368 modules), two compiles at a time, on one runner.
- Its results branch carried the committed results/explain/fc6-certs.txt. The old Pack step copied it because the run produced none.

**Runner speed (measured)**
- FiveAxioms.L2B.K56.RS took 119 s on a GitHub runner (run 51814981067, kbuild_all.out) and 168 s in this container under load.
- So the runners are not slower than local, and local costs can be used directly.

**FC7 local cost**
- Recorded (PROGRESS FC7): KW 58 s; L0–L7 14 s each; Q0–Q62 about 150 s each; AggQ and AggS0–3 about 160 s each; Agg 134 s; D column tables 22–43 s; D atom tables about 360 s (nRa per-a modules 53–125 s); contexts 38 CPU-min at I* = 30, and about 84 CPU-min at I* = 56 (doc 3: 2,529 s wall at 2 jobs).
- Measured now on seed 1 (sequential, container shared with other jobs): DLit 487 s. Further entries are in the PROGRESS log.
- Together that is about 13 CPU-h per seed for FC6 + FC7, so the single fc7 job per seed could also exceed the limit. It is split the same way.

**What changed**
- `analysis/fc7_ci.py`:
  - `plan`: per seed, the module DAG of the FC6 tree plus aggregates, and the FC7 seed stages for diag/look1. It is cut into waves of dependency levels. Consecutive levels costing under 30 local CPU-min in total share one job. Larger levels are split into shards of about 20 local CPU-min, longest-first onto the least-loaded shard, with at most 48 shards. Per-module costs are the recorded family costs ×1.5.
  - `generic`, `modules`.
  - `summary`, which now reads only the run's downloaded evidence.
- `analysis/fc7_ci.sh`:
  - `wave`: compiles one shard level by level, 2 at a time; the D atom tables 1 at a time.
  - `gen`: the untracked FC7 sources. It refuses if a tracked file under lean/, analysis/ or fiveax/ changes.
  - `audit`: checks every planned module was compiled in this run, then runs the fc6_certs.sh and fc7_certs.sh audit blocks without recompiling. The output is stamped "run <id>".
- `.github/workflows/fc7-audit.yml`: modes diag, look1 and conf (seeds 2–4, FC6 trees only). Jobs:
  - plan;
  - waves w0…w11, with matrices from the plan;
  - final per seed (audit, seed tree for contexts);
  - ctx: one context per job in look1, 128 jobs;
  - assemble.

**Packaging and evidence**
- Every job first deletes the committed results/explain/fc6-certs*.txt, fc7-certs*.txt and fc7-ctx/.
- assemble works only in fresh directories (ev/, ci_out/) filled from this run's artifacts. The audit artifacts come from the prep run when look1 reuses trees.
- Each context output carries a `.run` stamp with the run id.
- The summary checks the run stamps and lists every missing piece as "MISSING EVIDENCE: …". The run fails if any is missing.

**Unchanged**
- No pinned file, statement, E, dsl.py, e_mirror.py, or the Lean or Python generators (fc6_*, fc7_atoms/dtab/dlit/ctx).
- The modules compiled and the audit names are the same as fc6_certs.sh, fc7_certs.sh and fc7_ctx.sh.

**Test (stream 8 / DIAGNOSTICS only)**
- Local: plan for diag; the audit stage on seed 1 (all 541 modules present; FC6 11/11 and FC7 5/5 standard axioms, 23 s); the summary on partial evidence (lists the missing audits and contexts, exit 1); a wave shard.
- CI: a new diag run. The author's OK is needed before any look1 dispatch.

## FC-CONF-PREP (2026-12-26): E tables for the confirmation seeds 2–4 (separate prep step, before any seed 2–4 E)
**Author's approval (verbatim, two messages):**
1. "Approved, as a separate prep step with its own AMENDMENTS entry (e.g. FC-CONF-PREP), finished before any seed 2–4 E is computed: 1. Change analysis/fc6_htab.py only to remove the seed hard-coding: read SX from the seed's A8 data, and check FROZEN_MAXR against that seed's own FC3 file. No other logic changes. 2. Regression test first: rerun the changed fc6_htab.py for seeds 0 and 1 and confirm T0/ and T1/ come out byte-identical to the committed ones. If it's cheap, also confirm fc3_dsl.py reproduces seed 0's committed FC3 file. If anything differs, stop and report. 3. Build FC3 and T2–T4 for seeds 2–4 with the committed scripts plus this change. Use checkpoints and the DIAGNOSTICS stream only, never decision data. Report each seed's FC3 cap check (ops/pair ≤ 254,016, table entries ≤ 258,048); if a seed exceeds a cap, stop and report. 4. Hash all generated files (FC3 results, T2–T4) into AMENDMENTS and the ledger before computing any seed 2–4 E. Then resume the confirmation with the existing seed-2 sample and the pre-registered draws for seeds 3 and 4. Kernel checks: unless FC_PREREG says otherwise (if it does, follow it and tell me), a seed counts as confirmed only once its tables are kernel-checked and its FC-T1 instance is proved with standard axioms only. Coverage doesn't need to wait for the checks. If any table or instance fails a kernel check, that seed is reported as not certified; no regeneration or code change without my OK."
2. "Seeds 2–4: approved. The regression differences (import headers, FC3 run-time field) are acceptable, on two conditions: Record in AMENDMENTS a diff showing that, ignoring import lines and the run-time field, the regenerated T0/T1/FC3 outputs are byte-identical to the committed ones. T2–T4 must use the same import layout as the committed T0/T1, applied by the same procedure. Document which procedure. Then build FC3 and T2–T4, hash everything into AMENDMENTS and the ledger before any seed 2–4 E is computed, and resume the confirmation as already approved. Run the seed 2–4 table kernel checks with the same split workflow."

**Kernel-check labels**
- FC_PREREG §5 (Labels): "CI-checked" means GitHub runners with untrusted oleans. "Gold-checked" means a clean rebuild on one machine plus `lake comparator` with Lean and nanoda. "Kernel-checked" in the paper means gold-checked.
- Following it, a seed 2–4 certificate from the split workflow (mode conf) is reported as CI-checked.
- "Kernel-checked (gold)" needs the gold build, which is still open for seeds 0 and 1 too (CX3).

**Code change (analysis/fc6_htab.py, 2 lines, no other logic)**
```
-FROZEN_MAXR = {0: 7.15811516802456e-14, 1: 6.607593356676238e-14}[SEED]       # results/explain/fc3-dsl-s{s}-r16.json
+FROZEN_MAXR = __import__("json").loads((RT / f"results/explain/fc3-dsl-s{SEED}-r16.json").read_text())["max_table_radius"]   # the seed's own FC3 file (FC-CONF-PREP)
-D = f"A8.D{SEED}"; SX = 38 if SEED == 0 else 36
+D = f"A8.D{SEED}"; SX = int(__import__("re").search(r"\n  sx := (\d+)", (RT / ("lean/FiveAxioms/A8/Data.lean" if SEED == 0 else f"lean/FiveAxioms/A8/S{SEED}/Data.lean")).read_text()).group(1))   # the seed's A8 scale (FC-CONF-PREP)
```
- A8 sx by seed: 38, 36, 35, 35, 36. The FC3 values for seeds 0 and 1 equal the removed constants exactly.

**Regression** (full evidence: results/explain/fc-conf-prep-regression.txt; scratch worktree of d841365, no pinned file touched)
- **Changed vs original fc6_htab.py:** identical output for seeds 0 and 1 (`diff -r` of T0/, T1/ and fc6-htab-s{0,1}.json).
- **A. All seven generators, run directly, seeds 0 and 1:**
  - 138 files differ from the committed T0/T1, all H/V-family modules.
  - 0 files differ in any line other than an `import` line.
  - JSON metadata and the R, P, G and E tables, EDef and EInst are byte-identical.
- **C. fc3_dsl.py 0 64 (FC_IV_LONG=1, FC_ER_RANK=16):** differs from the committed fc3-dsl-s0-r16.json only in `"seconds"` (83.88 vs 88.61). Ignoring that run-time field, the files are identical.

**Import-layout procedure (applied to T2–T4)**
- The committed T0/T1 H_* and V_* modules (with HTab, VTab, VFrames) were generated at e7097cb. That was before analysis/flat_imports.py existed (7c46241), so they carry the generator's own import list.
- The current generators pass every header through `flat_imports.flatten_text`. DECISIONS "FC6 imports and lake logs" records this: "same environment"; "The table generators keep their current headers".
- The new driver analysis/fc_noflat.py disables only that rewrite and runs the unmodified generator:
  - `python fc_noflat.py fc6_htab.py SEED` and `python fc_noflat.py fc6_vtab.py SEED`;
  - rtab, ptab, gram, etab and einst run directly, since their committed T0/T1 files carry the flattened headers.
- **B. Check of this procedure on seeds 0 and 1:** all seven generators give 0 differing files. T0/ and T1/ are byte-identical to the committed ones.

**Build (DIAGNOSTICS stream 8 and checkpoints only; no decision data)**
- **FC3, all three seeds:** fc3_dsl.py SEED 64 and fc3_dl.py SEED 20000, with FC_IV_LONG=1 and FC_ER_RANK=16.

  | Seed | Ops/pair (cap 254,016) | Table entries (cap 258,048) | Certified | Violations | DSL coverage on 3,584 pairs | Max radius |
  |---|---|---|---|---|---|---|
  | 2 | 168,104 | 173,880 | yes | 0 | 0.9320 | 6.60e-14 |
  | 3 | 168,104 | 173,880 | yes | 0 | 0.8398 | 7.37e-14 |
  | 4 | 168,104 | 173,880 | yes | 0 | 0.9294 | 7.29e-14 |

  Every seed is within both caps.
- **T2:** built by the layout procedure (htab and vtab through fc_noflat.py, then rtab, ptab, gram, etab, einst).
  - File set equal to T1's FC6 set: 378 files, plus the module lists.
  - Every import header is equal to T1's after renaming the seed.
- **T3 and T4: not built.** analysis/fc6_htab.py stopped in its own exactness check, before writing any Lean:
  - seed 3: `AssertionError ('Fr', 0, 0, 3)`;
  - seed 4: `AssertionError ('Fr', 0, 0, 4)`.
  - The empty T3/ and T4/ directories it had created were removed. Nothing was regenerated, and no code was changed.

**Diagnosis (read-only scratch copies of the generator; nothing written)**

H_Fr entries outside the table radius, |H·A − cent(e0)·FR·B| > RADN:

| Seed | Over radius | Max ratio to radius |
|---|---|---|
| 0 | 0 of 4,032 | 0.396 |
| 1 | 0 of 4,032 | 0.715 |
| 2 | 0 of 4,032 | 0.906 |
| 3 | 1 of 4,032 | 1.004 |
| 4 | 11 of 4,032 | 1.875 |

The other five H frames stay at most 0.04 of their radius on every seed.

- **Cause:** fiveax/fc/dsl_tables.frames builds `Fr = g2 ⊙ Wv2 Wo2 r` with the readout direction `r` (tbv.r) entering as a float point, through `iv.matmul(iv.pt(Wo2), tbv.r)`, not as an enclosure of the exact `RQ = cent64(gf ⊙ U_t)` that Lean uses.
- **Effect:** the exact FR frame lies outside the float Fr interval in 103, 92, 158, 137 and 220 of 512 entries for seeds 0–4, by up to 0.97, 1.06, 1.33, 1.07 and 1.84 interval widths. The H_Fr and V_Fr radii (and cr) of FC-DEF-E therefore do not account for r's rounding.
- **Seeds 0 and 1 are not affected in soundness:** their H_Fr/V_Fr tables are kernel-checked entrywise against the exact FR (fc6-certs, standard axioms), and the residual slack covered the gap.
- **Seeds 3 and 4:** the frozen procedure produces radii that cannot be certified.
- **Status:** stopped and reported to the author. No seed 2–4 E has been computed. Any fix changes FC-DEF-E for every seed and is the author's decision.

**Hashes (recorded before any seed 2–4 E)**
- Manifest results/explain/fc-conf-prep-s2-files.sha256: sha256 c7b83264caf94cf5577b10fbb29342f72d0dddf1d5f150dd871ebc9352c28e24. It covers 388 files: the FC3 JSONs for seeds 2–4, fc6-{htab,vtab,rtab,etab}-s2.json, and all 378 files of FC/T2.
- Code:

  | File | sha256 |
  |---|---|
  | fc6_htab.py | 6dff75f0d4fd74c51fa00d9d5c8fa5e74cb4b7f226cfff834223149e23263763 |
  | fc_noflat.py | 7db6ad6bbbfdfe747461c395a4284942cbf6944fcd3a0b10e81edfdb618ae7f4 |
  | fc3_dsl.py | 301e45d9e1fa84b224cacba273e60484df832f42572518e1d40a5e68690b342f |
  | fc3_dl.py | 69ab9b81f3d3d1e9b5cf92e34bd98aa8c1cce2f093f99a2ac755c34373df088a |

  The other generators are unchanged at HEAD. fc_noflat.py's hash differs from the one in the regression evidence (1db307c1…) only by its docstring, which now states the run order.
- The same hashes are in the ledger entry `"prep": "FC-CONF-PREP"`.

### FC-CI-SPLIT-2 (CI tooling only; 2026-12-26)
**What happened.** The FC-CI-SPLIT diag run 51941684243 (five-axioms-ci 2cd1273, from caa461e) failed without compiling anything:
- Both wave-0 jobs stopped at "download plan": `Artifact not found for name: plan` (job log, relayed by the author).
- The plan job never reached its upload steps. It wrote its wave outputs, then spent its 120-minute limit in the generic `lake build` step.
- Every later job was skipped. The summary refused, listing all 8 missing items as MISSING EVIDENCE. No committed log was counted.

**Measured locally (fresh clone of 2cd1273, the wave stage itself).**
- The 53 generic FiveAxioms modules compile in 2,080 CPU-s with `lean -o`, all exit 0.
- A8.Data takes 845 s and A8.S1.Data 847 s. Defs, KVec and Kron take 67–79 s each; every other generic module takes ≤ 20 s.
- So the 2 hours were not compile time. A `lake build` over these roots goes through lake. analysis/fc6_certs.sh already records the reason to avoid that: lake re-reports the non-module Defs.lean once per import path.
- Wave 0 of seed 0 (Frames, KW, KW2) compiles in 38–87 s per module through the CI wave stage.

**Fix (CI tooling only; no statement, E, dsl.py, e_mirror.py or pinned file touched).**
1. The plan job builds nothing. analysis/fc7_ci.py `generic_graph` adds every FiveAxioms module the seed trees import as its own planned waves, with job artifacts `ob-sg-*`. These run before the seed waves and compile with `lean -o` exactly like the seed modules.
   - Generic costs come from the measurement above, ×1.5 (`GENERIC_COST`).
   - Diag plan: 3 generic waves (the two A8 data modules each get their own shard), then the 10 seed waves per seed. MAX_WAVES = NW = 24.
2. Every seed-wave and final job installs `ob-sg-*` and then its own seed's `ob-s<seed>-*` artifacts.
3. Waves and final run only if `needs.plan.result == 'success'`. A failed or timed-out plan job can no longer start waves.
4. The plan and shard uploads use `if-no-files-found: error`.
5. A job that ends before compiling writes `NO MODULES COMPILED - job <status> before its compile step (wave, seed, shard)`, which goes into kbuild_all.txt.
6. The Tools step installs `time` and `zstd` whenever either is missing.
7. The workflow generator is now in the repository (analysis/fc7_ci_wf.py) and reproduces the YAML byte for byte.

The summary and packaging rules of FC-CI-SPLIT are unchanged: only this run's evidence counts, and missing evidence fails the run.
**Dispatch order unchanged:** diag must pass, then the author's OK, then look1 with prep_run_id.

### FC-AMEND-FR: enclosure of r in the Fr frame (author decision, 2026-12-26)
**Author decision, verbatim (logged before any code change):**

> Decision 1: Option B, with these guardrails. Log this verbatim in AMENDMENTS and DECISIONS before changing any code.
>
> 1. One fix only: in fiveax/fc/dsl_tables.py, enclose r in a rigorous interval exactly the way the other five tables do. No other procedure change. The AMENDMENTS entry must include the full diff and what had been seen when the fix was decided: look-1 results for seeds 0 and 1, seed 2's drawn sample (no E computed), the Fr self-check failures on seeds 3 and 4, and that seeds 3 and 4 have not been drawn.
> 2. Show it only widens: on all five seeds, every new Fr radius ≥ the old one, and new E ≥ old E on every pair where both exist (diagnostic and look-1). If this fails anywhere, stop and report.
> 3. Re-run the generator self-check on all five seeds with the fixed code, and report the worst entry vs radius for every table, before drawing seeds 3 and 4.
> 4. Seeds 0 and 1: regenerate T0/T1, re-run their Lean table checks, re-prove fc5_s0/fc5_s1 (standard axioms only), and re-pin the changed files with a hash refresh. Recompute look-1 E on the same, already-drawn samples at the same α. This is a re-evaluation of look 1 under the amendment, not a new look. Report old vs new coverage, CP bound, violations and fallback rate side by side.
> 5. Then run seeds 2–4 with the fixed procedure: seed 2 on its already-drawn sample, seeds 3 and 4 drawn exactly as pre-registered.
> 6. The fix is final. If the fixed procedure still fails to produce a valid certificate for any seed (self-check or Lean table check), that seed counts as a confirmation failure, with no second fix. Infrastructure failures (timeouts, OOM) are not procedure failures; rerun those.
> 7. For the paper, report both readings: strict (procedure as originally frozen, giving B4, blocked by this bug) and amended, with the full diagnosis.
>
> Decision 2: agreed, don't evaluate seed 2 until the fix is in.
>
> CI: let the current diag run finish as a test of the CI setup. Then give me the plan for regenerating and kernel-checking T0–T4 with the split workflow, and the new diag/look1 dispatch on the new tables.

**State when the fix was decided (seen first):**
- Look-1 results for seeds 0 and 1 (results/fc-look1-s01.json, code 50bbd7e): seed 0 coverage 0.9035, CP lower 0.8964; seed 1 coverage 0.9123, CP lower 0.9055; 0 violations; fallback 0.87% and 0.68%; GO.
- Seed 2: look-1 sample drawn and ledgered (sha256 57c1e7aa9a3d8f4a9a4063b0263174280ae57790bfd71a31da4f73c3dcaa8299). No E computed on it.
- Seeds 3 and 4: fc6_htab Fr self-check failures (seed 3: 1 of 4,032 entries over radius, ratio 1.0044; seed 4: 11 entries, ratio 1.8752). Their FC3 files and the diagnosis are in FC-CONF-PREP.
- Seeds 3 and 4: not drawn.
- **Status:** PENDING. The diff, the widening check and the self-check results are added below as each step completes.

**Step 1: the fix (fiveax/fc/dsl_tables.py only; sha256 75d6f9c0… → 96ad073d…).**
Lean's frame is `RQ = cent64(hadL gf (ucol U t))`, which is 512 · P(g_f ⊙ (U − mean_K U)). The old code took the float `r = P(g_f ⊙ Uc)` (analysis/fc2_twin.py:12) as an exact point. The new code computes the same expression in outward-rounded interval arithmetic, with the centring inside the intervals, as the Fq/qy frames do (`centre(iv.pt(qV))`). No other line changed.
```diff
diff --git a/fiveax/fc/dsl_tables.py b/fiveax/fc/dsl_tables.py
index 1a6a4df..32cf97b 100644
--- a/fiveax/fc/dsl_tables.py
+++ b/fiveax/fc/dsl_tables.py
@@ -20,10 +20,12 @@ def to_tab(x: I) -> dict[str, Any]:
 
 def frames(tbv: Tables) -> dict[str, I]:
     """frame vectors (columns) for the projections, as interval matrices [64, r]."""
-    w = tbv.w; g2, b2 = w.ln[1]
+    w = tbv.w; g2, b2 = w.ln[1]; gf = w.ln[2][0]
     pq = centre(iv.pt(tbv.qV.T)); pq = I(pq.lo.T.copy(), pq.hi.T.copy())                    # P q_r
     Wo_pq = iv.bmm(iv.pt(w.Wo[1]), pq, "ab,bc->ac"); WvWo_pq = iv.bmm(iv.pt(w.Wv[1]), Wo_pq, "ab,bc->ac")
-    Wo_r = iv.matmul(iv.pt(w.Wo[1]), tbv.r); WvWo_r = iv.bmm(iv.pt(w.Wv[1]), Wo_r, "ab,bc->ac")
+    Ui = iv.pt(w.U); mu = Ui.sum(-1) * (1.0 / Ui.lo.shape[-1]); gU = iv.pt(gf[:, None]) * (Ui - I(mu.lo[:, None], mu.hi[:, None]))
+    rr = centre(I(gU.lo.T.copy(), gU.hi.T.copy())); rr = I(rr.lo.T.copy(), rr.hi.T.copy())   # r = P(gf * Uc) enclosed (FC-AMEND-FR)
+    Wo_r = iv.bmm(iv.pt(w.Wo[1]), rr, "ab,bc->ac"); WvWo_r = iv.bmm(iv.pt(w.Wv[1]), Wo_r, "ab,bc->ac")
     g = iv.pt(g2[:, None])
     return dict(al=iv.pt(tbv.al), be=iv.pt(tbv.be), pV=iv.pt(tbv.pV), Fq=g * WvWo_pq, Fr=g * WvWo_r, qy=pq,
                 _cq=iv.bmm(iv.pt(b2[None]), WvWo_pq, "ab,bc->ac")[0], _cr=iv.bmm(iv.pt(b2[None]), WvWo_r, "ab,bc->ac")[0])
```
**Step 2: it only widens (DIAGNOSTICS stream 8; old and new tables built from the same Tables object; scratch script `widen.py`).**
- Only H_Fr and V_Fr change, in centre and radius. All other tables are identical in points and radii. The largest table radius, which is the FC3 frozen value, is unchanged.

  | Seed | H_Fr radius old → new | V_Fr radius old → new | Pairs (64 contexts) | new E < old E | Largest increase | Coverage at 0.5, old = new |
  |---|---|---|---|---|---|---|
  | 0 | 7.20e-17 → 1.58e-16 | 2.43e-16 → 3.38e-16 | 3,584 | 0 | 1.6e-13 | 0.8901 |
  | 1 | 1.14e-16 → 2.60e-16 | 4.03e-16 → 5.68e-16 | 3,584 | 0 | 7.2e-12 | 0.9029 |
  | 2 | 8.96e-17 → 2.02e-16 | 3.38e-16 → 4.82e-16 | 3,456 | 0 | 6.4e-14 | 0.9320 |
  | 3 | 1.19e-16 → 2.71e-16 | 3.88e-16 → 5.80e-16 | 3,584 | 0 | 1.5e-13 | 0.8398 |
  | 4 | 9.39e-17 → 2.00e-16 | 3.04e-16 → 4.17e-16 | 3,584 | 0 | 1.8e-13 | 0.9294 |

- No pair changed between finite and infinite. No pair crossed 0.5.
- The old Fr intervals are not contained in the new ones, because their centres were shifted by r's rounding. That is the bug; the check here is on radii and on E.
- The exact-rational mirror comparison (fc_look --diag) and the look-1 pairwise comparison (against the exact per-pair E stored in results/fc-look1-s01.json) are reported below as they complete.

**Step 3: generator self-checks, fixed code, all five seeds.** All seven generators exit 0 on every seed. The import-layout procedure was used, run in a scratch worktree.

Worst |deviation| / radius per table, from recorders inserted before each self-check assert in scratch copies (`instrument.py`). The plain generators then reproduced byte-identical output.

| Table | s0 | s1 | s2 | s3 | s4 |
|---|---|---|---|---|---|
| H_al | 0.0185 | 0.0219 | 0.0394 | 0.0209 | 0.0185 |
| H_be | 0.0121 | 0.0147 | 0.0140 | 0.0118 | 0.0194 |
| H_pV | 0.0207 | 0.0272 | 0.0223 | 0.0225 | 0.0189 |
| H_qy | 0.0201 | 0.0190 | 0.0206 | 0.0140 | 0.0186 |
| H_Fq | 0.0114 | 0.0076 | 0.0068 | 0.0095 | 0.0051 |
| H_Fr | 0.0019 | 0.0019 | 0.0020 | 0.0028 | 0.0017 |
| V_al | 0.0030 | 0.0026 | 0.0035 | 0.0032 | 0.0043 |
| V_be | 0.0028 | 0.0024 | 0.0025 | 0.0029 | 0.0018 |
| V_pV | 0.0024 | 0.0016 | 0.0021 | 0.0027 | 0.0024 |
| V_qy | 0.0051 | 0.0053 | 0.0044 | 0.0074 | 0.0026 |
| V_Fq | 0.0011 | 0.0016 | 0.0011 | 0.0009 | 0.0006 |
| V_Fr | 0.0004 | 0.0005 | 0.0007 | 0.0005 | 0.0007 |
| nRa | 0.0011 | 0.0012 | 0.0009 | 0.0009 | 0.0009 |
| sR | 0.0052 | 0.0056 | 0.0042 | 0.0068 | 0.0049 |
| nPR | 0.0062 | 0.0062 | 0.0042 | 0.0063 | 0.0046 |
| psi1 | 0.0262 | 0.0095 | 0.0299 | 0.0200 | 0.0150 |
| nv1 | 0.0040 | 0.0038 | 0.0030 | 0.0046 | 0.0036 |
| nEt2 | 0.0000 | 0.0000 | 0.0000 | 0.0000 | 0.0000 |

- gram and einst have only exact pass/fail checks; both pass on every seed.
- Before the fix, H_Fr was at 0.396, 0.715, 0.906, 1.004 and 1.875 of its radius for seeds 0–4.

**Changed generated files.** Per seed exactly six Lean files change, one line each: Frames, HTab, H_Fr_D, VFrames, VTab, V_Fr_D. fc6-htab/vtab-s<seed>.json also change.
- **Pinned (8):** FC/T0 and FC/T1 Frames.lean, H_Fr_D.lean, VFrames.lean, V_Fr_D.lean. They need the author's hash refresh, because the agent cannot change pinned files.
- FC/T3 and FC/T4 now build: 378 files each.

**Step 2, exact E (exact-rational mirror, fc_look --diag 1000, stream 8; old tables in the main tree, new tables in a scratch tree).**

| Seed | Pairs | new < old | Equal (= fallback pairs) | Largest increase | Coverage old / new | Violations |
|---|---|---|---|---|---|---|
| 0 | 1,000 | 0 | 4 | 2.25e-14 | 0.905 / 0.905 | 0 / 0 |
| 1 | 1,000 | 0 | 12 | 4.53e-14 | 0.902 / 0.902 | 0 / 0 |
| 2 | 1,000 | 0 | 4 | 2.24e-14 | 0.938 / 0.938 | 0 / 0 |
| 3 | 1,000 | (no old tables) | – | – | – / 0.865 | 0 |
| 4 | 1,000 | (no old tables) | – | – | – / 0.945 | 0 |

- No fallback status changed on any pair.
- Evidence: results/explain/fc-amend-fr-mirror-old-n1000-s012.json and -new-n1000-s01234.json.
- The look-1 pairwise check will be made at the step-4 re-evaluation, against the exact per-pair E stored in results/fc-look1-s01.json.

**Hashes before any seed 2–4 E (step 5 inputs).**
- Manifest results/explain/fc-amend-fr-s234-files.sha256 (sha256 cff5736f9487700e0028fcf207894bc5e498a1362a31f0183f82bbb16ef7c351) covers 1,153 files:
  - dsl_tables.py (96ad073d…);
  - the FC3 JSONs for seeds 2–4;
  - fc6-{htab,vtab,rtab,etab}-s{2,3,4}.json;
  - every file of FC/T2, FC/T3 and FC/T4.
- The same hashes are in the ledger entry `"amendment": "FC-AMEND-FR"`.
- **FC-CONF-PREP's T2 manifest is superseded for H_Fr/V_Fr:** six T2 files changed under the fix.

**T0/T1 re-pin set, staged for the author (not applied).**
- 12 Lean files and 4 fc6 JSONs. The pinned ones are T0/T1 Frames, H_Fr_D, VFrames and V_Fr_D.
- New hashes:
  - T0: Frames 78998bf6…, H_Fr_D edbe9567…, VFrames 84c10dc4…, V_Fr_D 4e25d797…
  - T1: Frames 17834266…, H_Fr_D e58c6141…, VFrames 771589d1…, V_Fr_D 9759a6d0…
- The full list is in REPIN.sha256 of the re-pin package.

### FC-CI-SPLIT-3 (CI tooling only; 2026-12-26)
**Diag run 51985781989 (five-axioms-ci 3e2a109, from 6de0d61):**
- The plan job, all 3 generic waves and seed 0's first seed wave passed.
  - Generic A8 data took 800 s and 547 s on the runners.
  - Every generic module exited 0.
- Seed 1's first wave failed in 3 minutes at `lake exe cache get`: `lake: command not found`.
  - Its Tools step had run `curl … | sh` without pipefail. A failed elan download therefore installed nothing and still exited 0. This is an infrastructure failure, not a code or procedure failure.
- Every later job was skipped. The summary refused, listing seed 1's 4 missing items.

**Fix (CI tooling only):**
- **elan:** downloaded to a file, up to 5 attempts with back-off. The job fails with `ELAN NOT INSTALLED` unless `~/.elan/bin/lake` exists.
- **Mathlib cache:** `lake exe cache get` is retried up to 3 times. The step fails if all attempts fail.
- **Results branch:** now `ci/fc7-<mode>-results-<run_id>-<run_attempt>`, so a "Re-run failed jobs" attempt can push its own results instead of colliding with the first attempt's branch.

**Not re-run:** the run is not re-dispatched. Its seed trees are superseded by FC-AMEND-FR, which changes T0/T1. The next diag runs on the regenerated tables.

### FC-PIN-3 and FC-REEVAL (author approval, 2026-12-26)
**Author approval, verbatim (logged before applying either):**

> Both approved.
>
> 1. T0/T1 re-pin (FC-PIN-3): authorised as you describe: copy the 16 files in, keep the pinned ones read-only, refresh FROZEN.sha256 with freeze.py freeze, confirm it still lists 345 files, and log it as FC-PIN-3 with old→new hashes. Include a diff summary showing the pinned changes are confined to the Fr frames/tables, and say why HTab, VTab and the 4 JSONs changed (only where they depend on Fr). If anything else changed, stop and report.
>
> 2. --reeval patch to analysis/fc_look.py: authorised. Conditions: behaviour without --reeval is unchanged (run the existing unit tests, plus a check that normal mode on a fake FC0 hash gives byte-identical output to the old script); --reeval verifies the sample against the ledger by hash; and results/fc-look1-s01.json keeps the same SHA-256 before and after (record both). Log the patch in AMENDMENTS.
>
> Order: don't wait for diag for the local work. Right after the re-pin, run the look-1 re-evaluation (step 4) and then the seeds 2–4 evaluation (step 5) locally, in parallel with the conf and diag CI runs. Certification rules are unchanged: any seed whose tables or fc5 instance fail a kernel check counts as failed, seeds 0/1 under the amendment included.
>
> Then send me the bundle with push commands and dispatch steps for conf and diag, to run in parallel. Look1 still waits for my OK after diag passes.

**FC-PIN-3, applied 2026-12-26.**
- The 16 staged files were copied in. The 8 pinned ones are read-only again (mode 444).
- `freeze.py freeze` lists **345 files**, and `freeze.py verify` reports OK G1.
- /etc/fiveax/FROZEN.sha256 went from sha256 9416b63c… to 55b38b44…. Its diff is exactly these 8 entries; no other line changed.

| File | old sha256 | new sha256 |
|---|---|---|
| lean/FiveAxioms/FC/T0/Frames.lean (pinned) | b8d7e520ec4ec4cb17849f1cc4b09c82842aaf087a0925df93b773b0698ed32b | 78998bf6c152ae0b93ec3e01cc65d101c7ac6504f8bcd0106e741ad4db421b46 |
| lean/FiveAxioms/FC/T0/HTab.lean | ac5294a4be912ac7fba91c6d5e7c02681e69b27abc8a51b303e96ff7ed00da9c | f8e7dc84c23770bed87a89026cc46bc8c78973e0a35d8003a5092945f31dee40 |
| lean/FiveAxioms/FC/T0/H_Fr_D.lean (pinned) | aff3df02bf8ae98451b6591a9b5354a33ed4be9ec6483afcb9ee8b6e1cb74931 | edbe95678b2d65528f9830ba33e9eb5d02271ac4d903bbcf6f0c26f7a6796fe0 |
| lean/FiveAxioms/FC/T0/VFrames.lean (pinned) | 9ead64f138f0255f11ace3a23776fbecc11d781854e71cf6352f147ca75986f3 | 84c10dc44cdb3288cc02416fedc3bcbe377be9dab7dedaf2555eb731adac638c |
| lean/FiveAxioms/FC/T0/VTab.lean | 3706170f2eac25ce13dd8d8aef06c1d717f89134356f2d3fb40f89dbd1b3a95d | 7eb3cc2a08ba6d6e82306c24a710343e35cd281dd07cb1132028bec287634a89 |
| lean/FiveAxioms/FC/T0/V_Fr_D.lean (pinned) | d269eddfd649fc96d454f00b46437daaadca481278c42737b4ed81d15578fd15 | 4e25d79747a814e262a335b03d188fdb2448e0b9bc26fe965f879c9b0f3e9962 |
| lean/FiveAxioms/FC/T1/Frames.lean (pinned) | b4ca26306f3f0eae142cdcfcd319f06bc8716dec4bfd8eb57d95b476fc888ad7 | 17834266b72c7bd504e5e07bced46251c2f2d8da4ec93134c17c5dfc87b36b9b |
| lean/FiveAxioms/FC/T1/HTab.lean | 09c512479829d48d0d2f60a930773378b76464839e412f225137be0f256eea1f | 7de646b419bf87b57bf287130c9b9fe2b1f8676325093ca6706e0b68ab73c93d |
| lean/FiveAxioms/FC/T1/H_Fr_D.lean (pinned) | 891b015d3c7702764bcca4437c5c5f33148fec00edb6d9e52daa6e7cf976eeca | e58c6141ae503b32915f1e61c3357074cebccdc852a4513f13a2d97d0a1ae203 |
| lean/FiveAxioms/FC/T1/VFrames.lean (pinned) | 13c7980e779f396c5afde1091a67318f119b0688742d7d1a19c4047a6f61e7f4 | 771589d16359d5667e4a88a6d4d2ccb8af22ec2b1259aa83bc6bd9503fdaa149 |
| lean/FiveAxioms/FC/T1/VTab.lean | ae94c3c85dbea4dd5c9f278549e1cbbae36a1146326b88647b42ff69f8daa862 | 5abe133aac6dac11d7433546bb35e45cf7048ce15beb3f56a8c86a00315e1a41 |
| lean/FiveAxioms/FC/T1/V_Fr_D.lean (pinned) | a354b55619da9bd0ff0eeb55876eadabc9198e030999d2b8cb80e791d2bf1b7f | 9759a6d05900d89163959957ecfd609241bbad13bf4c0a2126551e92d8705650 |
| results/explain/fc6-htab-s0.json | 33fa0d622246f7c29e7402412e965fba5ad7c329e1cce7367acf4c790112c6de | f74c005a9c06dd25a4ef950d6e1601b530ef2d6b4685598e347ac9f415b2a379 |
| results/explain/fc6-htab-s1.json | 3dce88057dd46be12d668409708af8f3050e54dbe48876f1e4a954cadac7238b | f5a1cfb20bfc156e60c309aa3c9aa09d1e637542a940f178adf28228720ad352 |
| results/explain/fc6-vtab-s0.json | da6bdc2e86efb7827ea37eba776c0bd957b7756f2551e3d443f1ac84649af33d | 5e46ac0e5edbb7d9c609312e69ed65f6fe5523f27c8a31f73f06856b3c3a25a4 |
| results/explain/fc6-vtab-s1.json | 0a64f9f36d74e9d00976d39ee21529718e99bf2e96e95a781e9bc160ec045259 | 60310b818ed46a88efb337cb0f23a36f19ffbc6ce5fce7c447affd70f3fab764 |

**Diff summary: every change is an Fr entry, one changed line per Lean file.** Checked by line diff and, for the JSONs, by a key-path diff.
- **Frames.lean:** `H_Fr_RADN`, the integer radius of the H_Fr check.
- **H_Fr_D.lean:** `HP_Fr`, the packed H_Fr points.
- **VFrames.lean:** `V_Fr_RADN`.
- **V_Fr_D.lean:** `VP_Fr`, the packed V_Fr points.
- **HTab.lean and VTab.lean (not pinned):** only the doc comment `**H_Fr certified** (radius … ≤ RADN/…)` and its V counterpart, which quote the Fr radius. No definition or theorem changed.
- **fc6-htab-s0/s1.json and fc6-vtab-s0/s1.json:** only the keys `Fr.RADN` and `Fr.rad`, the generator's record of the same radius.
- Nothing else in FC/T0 or FC/T1 changed.

**FC-REEVAL: `--reeval` option of analysis/fc_look.py.** sha256 changed from the committed version to 7f902874…; the diff is below.
```diff
--- analysis/fc_look.py	2026-12-25 18:51:14.537921002 +0000
+++ analysis/fc_look.py (new)	2026-12-26 19:58:07.369059897 +0000
@@ -193,6 +193,8 @@
     ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1])
     ap.add_argument("--jobs", type=int, default=4)
     ap.add_argument("--audit-docs", action="store_true")
+    ap.add_argument("--reeval", help="re-evaluate an already-drawn look under an amendment (e.g. FC-AMEND-FR): never draws; "
+                                      "ledger event 'reeval'; writes results/fc-look<k>-s<seeds>-<REEVAL>.json")
     a = ap.parse_args()
     t00 = time.time()
     log = lambda m: print(f"[{time.time() - t00:7.1f}s] {m}", flush=True)
@@ -219,7 +221,12 @@
         sha = sample_sha(k, s, stream, ISTAR, X, pos)
         if tag == "DEC":
             prev = [r for r in ledger_rows() if r.get("look") == k and r.get("seed") == s and r.get("event") == "draw"]
-            if prev:
+            if a.reeval:
+                assert prev and prev[0]["sample_sha256"] == sha, "re-evaluation needs the identical, already-ledgered sample"
+                ledger_append({"look": k, "seed": s, "event": "reeval", "amendment": a.reeval, "sample_sha256": sha, "code_commit": head(),
+                               "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
+                log(f"seed {s}: re-evaluation under {a.reeval} of the ledgered sample")
+            elif prev:
                 assert prev[0]["sample_sha256"] == sha, "a different sample is already in the ledger for this look and seed"
                 ledger_append({"look": k, "seed": s, "event": "rerun", "sample_sha256": sha, "code_commit": head(),
                                "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())})
@@ -237,7 +244,7 @@
     design = [str(s) for s in (0, 1) if str(s) in res["seeds"]]
     if len(design) == 2:
         res["GO"] = all(res["seeds"][s]["cp_lower"] > GO_LOWER for s in design)
-    dst = (ROOT / f"results/fc-look{k}-s{''.join(map(str, a.seeds))}.json") if tag == "DEC" else \
+    dst = (ROOT / f"results/fc-look{k}-s{''.join(map(str, a.seeds))}{'-' + a.reeval if a.reeval else ''}.json") if tag == "DEC" else \
         (ROOT / f"results/explain/fc-look-diag-n{n}-s{''.join(map(str, a.seeds))}.json")
     dst.write_text(json.dumps(res, indent=1))
     log(f"wrote {dst.relative_to(ROOT)}" + (f"; GO = {res['GO']}" if "GO" in res else ""))
```
- **Unit tests:** tests/test_fc_look.py passes (7 tests).
- **Normal mode is byte-identical.** The old and new scripts were run in DECISION mode with a fake FC0 hash (`f`×40, so a fake stream), a temporary ledger, N = 40 on seed 0 with the real E mirror, a frozen clock and head `c0ffee`. Their outputs match byte for byte:
  - result JSON: sha256 eb0b14ea…;
  - ledger: 61db09b3…;
  - stdout: 3d684350….
- **`--reeval` checks:**
  - On that ledgered fake sample it logs `{"event": "reeval", "amendment": "FC-AMEND-FR", "sample_sha256": …}`, writes `fc-look1-s0-FC-AMEND-FR.json`, and gives the same per-seed result as normal mode.
  - With a different sample hash in the ledger, it refuses: `AssertionError: re-evaluation needs the identical, already-ledgered sample`.
  - With no draw in the ledger, it refuses in the same way. It never draws.
- **mypy:** one more `no-untyped-call` on the existing `log` lambda (26 → 27). The same pattern already occurs 5 times in main(); analysis/ is not in the strict mypy gate.
- **results/fc-look1-s01.json, before the patch:** sha256 0bbd4adb8675c7a568e84556d0f9e3b520a8ffad2d8f5e9bf88b3df9fda578c2. The after-value is recorded when the re-evaluation finishes.

**FC-AMEND-FR step 4: look 1 re-evaluated under the amendment, 2026-12-26/27. DECISION stream.**
- **What ran:** `fc_look.py --look 1 --seeds 0 1 --jobs 4 --reeval FC-AMEND-FR` at code commit 01e4362, on the ledgered samples. Ledger events `reeval` record sample_sha256 46ebdc3c… (seed 0) and b4a6e1c5… (seed 1); both match the draw rows.
- **Same α (0.01), same pairs.** This is not a new look.
- **Outputs:**
  - results/fc-look1-s01-FC-AMEND-FR.json, sha256 3c57a992…
  - results/explain/fc-amend-fr-look1-pairwise.json, sha256 9f2e4d92…
- **results/fc-look1-s01.json was unchanged:** sha256 before and after the run is 0bbd4adb8675c7a568e84556d0f9e3b520a8ffad2d8f5e9bf88b3df9fda578c2.
- **Pairwise check (step 2, look-1 half): new exact E ≥ old exact E on all 20,000 pairs.**
  - Pairs with new E < old E: 0.
  - Pairs with equal E: 87 (seed 0) and 68 (seed 1). These are exactly the fallback pairs (E = Bfb).
  - Largest increase: 8.3e-14 (seed 0) and 5.4e-14 (seed 1).
  - Fallback status changed on 0 pairs, and no pair crossed 0.5.

| seed | coverage old / new | CP lower old / new | violations | fallback rate |
|---|---|---|---|---|
| 0 | 0.9035 / 0.9035 | 0.89642 / 0.89642 | 0 / 0 | 0.0087 / 0.0087 |
| 1 | 0.9123 / 0.9123 | 0.90551 / 0.90551 | 0 / 0 | 0.0068 / 0.0068 |

The GO verdict is GO under both readings.
- **Strict reading:** GO, with tables that failed the Fr self-check.
- **Amended reading:** GO, with valid tables. Certification still needs the diag run (52008167536) to kernel-check T0/T1 and fc5_s0/s1.

**Step 5 has started.** Seed 2 runs on its ledgered sample. Its ledger event reads `rerun`: the sample was drawn and ledgered before the fix, and no E had ever been computed for it.

**FC-AMEND-FR step 5: infrastructure rerun, 2026-12-27.**
- **What happened:** attempt 1 (`fc_look.py --look 1 --seeds 2 3 4` at code commit 01e4362) was killed when the container restarted. Seed 4 was being evaluated at the time.
  - Seeds 2 and 3 had finished, but only in the log. The result JSON is written at the end, so no result file was written.
  - The log is kept as results/fc-look1-s234-attempt1-killed.log.
  - Seeds 3 and 4 had been drawn and ledgered before any E: sample_sha256 3b72c784… for seed 3 and cf627c2a… for seed 4.
- **Attempt 2:** the identical command, at the identical code commit 01e4362 (tree clean, freeze verify OK G1 345), on the identical ledgered samples. Each seed logs a ledger `rerun` event. This follows the GO rule: "Rerunning identical code on the identical sample after an infrastructure failure is fine; log it."
- **Attempt 1 results logged before it was killed:**
  - seed 2: coverage 0.9398, CP lower 0.9340, 0 violations, fallback 0.0033;
  - seed 3: coverage 0.8728, CP lower 0.8649, 0 violations, fallback 0.0185.
  - Attempt 2 must reproduce these exactly. The evaluation is deterministic.
- **Attempt 2** was killed by a second container restart during seed 3 (log: results/fc-look1-s234-attempt2-killed.log). Before that, it reproduced seed 2 exactly: coverage 0.9398, CP lower 0.9340, 0 violations, fallback 0.0033.
- **Attempt 3:** the same code and the same samples, run as one invocation per seed (`--seeds 3`, then `--seeds 4`, then `--seeds 2`), so a restart costs at most one seed.
  - Outputs are results/fc-look1-s{2,3,4}.json.
  - Each seed's evaluation is independent: same stream, rng, α and mirror. Splitting the invocation changes nothing in the procedure; only the output file names differ.
  - Each seed again logs a ledger `rerun` event.

### CI evidence for FC-AMEND-FR (runs #4 conf and #5 diag, snapshot cd0327f = local 01e4362)
**Author decision, verbatim (2026-12-27):**

> Look1: OK. I've dispatched fc7-audit with mode = look1, prep_run_id = 52008167536, on the current commit. Monitor it read-only and report when the results branch lands.
>
> Conf: record run #4 as evidence in AMENDMENTS. All kernel checks and axiom audits passed; the red final jobs come from the "Audit files" packaging bug. The fix is approved (CI tooling only): always copy the FC6 file and fail loudly if it's missing; copy the FC7 file only when mode ≠ conf, and fail loudly if it's missing in those modes. Push it only after look1 finishes, then give me the bundle and dispatch steps for a clean conf re-run. The paper cites the clean run; #4 stays in the record.

**Run 52008167536 (#5, mode diag): green.** Results branch ci/fc7-diag-results-52008167536-1.
- **Modules:** 1,135 compiled, all EXIT 0. That is 541 per seed for T0 and T1, as planned.
- **Axiom audits:** fc6-certs-s0/s1 (11 theorems each, including fc5_s0 and fc5_s1) and fc7-certs-s0/s1 (5 each) depend only on [propext, Classical.choice, Quot.sound]. Each file is stamped with run 52008167536.
- **Contexts:** 2 stream-8 contexts per seed (doc 3 and doc 18). Lean E = mirror E at all 56 positions, and ALL_OK is true.
- **Result:** seeds 0 and 1 under FC-AMEND-FR are CI-checked. The re-pinned T0/T1 tables and the re-proved fc5_s0/fc5_s1 use standard axioms only.

**Run 52008148189 (#4, mode conf): evidence complete and passing; the final jobs are red because of a packaging bug.** Results branch ci/fc7-conf-results-52008148189-1.
- **Modules:** 1,158 compiled, all EXIT 0. That is 372 per seed for T2, T3 and T4, as planned.
- **Axiom audits:** fc6-certs-s2/s3/s4 (11 theorems each, including fc5_s2, fc5_s3 and fc5_s4) depend only on [propext, Classical.choice, Quot.sound], with no error or sorryAx. Each file is stamped with run 52008148189.
- **Summary:** fc7-audit-summary.json has ALL_OK true, with nothing missing.
- **Independent check:** I re-checked all 7 audit files from runs #4 and #5 locally. They contain no other axioms, no error and no sorryAx.
- **Why the final jobs are red:** the step "Audit files" runs `cp …/fc6-certs-sS.txt …/fc7-certs-sS.txt aud/ 2>/dev/null; ls aud` under the runner's `bash -e`. Conf mode writes no fc7 file, so cp exits 1 after it has copied the fc6 file, and the step fails. The next step (`if: always()`) still uploaded the fc6 file.
- **Not a failure:** the "failed to pretty print expression" line printed for `#check @fc5m_s<S>` is a display message. It also appears in diag's passing audit.
- **Status:** seeds 2, 3 and 4 are CI-checked on this evidence. Run #4 stays in the record. The paper cites the clean conf re-run made after the fix (FC-CI-SPLIT-4).

**FC-AMEND-FR step 5: seeds 2–4 confirmation, DECISION stream, look 1, α = 0.01, code 01e4362.** Attempt 3 completed every seed.
- **Samples:** each seed's sample_sha256 equals its single ledger `draw` row.
  - seed 2: 57c1e7aa…, drawn before the fix; E was never computed before FC-AMEND-FR;
  - seed 3: 3b72c784…, drawn after the fix;
  - seed 4: cf627c2a…, drawn after the fix.
- **Ledger events per seed:**
  - seed 2: draw, then 3 reruns (attempts 1, 2 and 3);
  - seed 3: draw, then 2 reruns;
  - seed 4: draw, then 1 rerun.
- **Reproducibility:** attempt 3 reproduced every earlier completed result exactly.
  - seed 2 matched attempts 1 and 2;
  - seed 3 matched attempt 1.

| seed | coverage | CP lower (α 0.01) | violations | fallback rate | result file (sha256) |
|---|---|---|---|---|---|
| 2 | 0.9398 (9,398/10,000) | 0.93404 | 0 | 0.0033 | results/fc-look1-s2.json (26578eaf…) |
| 3 | 0.8728 (8,728/10,000) | 0.86485 | 0 | 0.0185 | results/fc-look1-s3.json (5caeb1da…) |
| 4 | 0.9464 (9,464/10,000) | 0.94093 | 0 | 0.0024 | results/fc-look1-s4.json (bbb4c1b1…) |

**Scoring, with the reading reported to the author on 2026-12-27.** A seed fails confirmation if any of these holds:
- its CP lower bound at α₁ is ≤ 0.80, the GO criterion applied per seed;
- it has any violation;
- its tables or fc5 instance fail a kernel check.

**Result:** 0 of 3 seeds fail, so B4 is not triggered.
- **Kernel checks:** CI-checked by run 52008148189 (#4). All 372 modules per seed compiled, and fc5_s2, fc5_s3 and fc5_s4 use standard axioms only. The clean conf re-run under FC-CI-SPLIT-4 is pending; the paper cites it.
- **Gold-checking** (`kernel-checked` in the paper) is a separate later step.
- **Strict reading:** the procedure as originally frozen gives B4, because the Fr self-check fails on seeds 3 and 4. The paper reports both readings with the full diagnosis (FC-AMEND-FR, guardrail 7).

### FC-CI-SPLIT-4: "Audit files" step (author-approved 2026-12-27, CI tooling only)
- **What changed:** the step `cp …fc6… …fc7… aud/ 2>/dev/null; ls aud` is replaced by:
  - copy fc6-certs-s<S>.txt every time, and fail with "MISSING FC6 AUDIT FILE" if it is missing;
  - copy fc7-certs-s<S>.txt only when `inputs.mode != conf`, and fail with "MISSING FC7 AUDIT FILE" if it is missing there.
- **Where:** generated by analysis/fc7_ci_wf.py. The workflow diff is that one step only, and the YAML still has 28 jobs.
- **Tests:** the four cases were tested under `bash -e`:
  - conf with fc6 only: exit 0;
  - conf without fc6: exit 1;
  - diag without fc7: exit 1;
  - look1 with both: exit 0.
- **No effect on proofs:** E, dsl.py, e_mirror.py, the statements and the pinned files are untouched.
- **Push:** only after the look1 run on cd0327f has finished, so its reuse of the diag tree is not affected. Then comes the clean conf re-run that the paper cites.

### FC7 kernel audit, look 1, on the FC-AMEND-FR tables: run 52108999046 (#6), green
- **Run:** mode look1 with prep_run_id 52008167536 (diag #5), on snapshot cd0327f = local 01e4362. Results branch ci/fc7-look1-results-52108999046-1.
- **Contexts:** 128, which is the 64 documents of `fc_look.audit_docs(1)` (picked by h_1) for each of seeds 0 and 1, with all positions 1…56.
  - Each context is kernel-checked in this run; every `.run` file reads 52108999046.
  - The summary has contexts_ok 64 per seed, the fc6 and fc7 audits ok, ALL_OK true, and nothing missing.
- **Independent local check of every file on the branch:**
  - The tag set equals audit_docs(1) for both seeds.
  - All 7,168 Lean theorems `Es … cc i = min (n / 2^64) (Bfb θ)` carry exactly the n in the twin JSON (`epos`).
  - The 53 positions where Lean's E is `Bfb` are exactly the JSON's fallback positions; there are 0 disagreements.
  - Every theorem depends only on [propext, Classical.choice, Quot.sound], and no file contains error or sorryAx.
- **Result:** the FC7 criterion is met on the amended T0/T1 tables, labelled CI-checked. Lean-evaluated E equals twin E exactly, as rationals, on all 64 contexts per seed.
