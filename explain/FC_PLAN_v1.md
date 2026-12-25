# Output-Level Certification of the A0 Induction Circuit After X9: A Plan That Gets Around the Oracle NO-GO

Output-level certification is still possible. What X9 ruled out is one specific theorem shape: a uniform ε for each φ-cell. Replace it with an **input-conditional certificate**, a single kernel-checked theorem `∀ c i, ‖net(c)_i − M(c)_i‖∞ ≤ E(c,i)`. Here E is an explicit function computed from certified atom tables, not a constant per cell. Then measure on fresh data how much A0 mass has E ≤ 0.5. X9's oracle argument does not apply to this target. The ceiling that does apply is the network's true error distribution, and diagnostics suggest it is far more favourable (mean random-context logit error 0.10–0.12). This ceiling must be measured before any proof is built.

## TL;DR

- **What X9 actually blocks:** X9 shows that no *constant per φ-cell* can be sound and ≤ 0.5 on more than 16.3% of clean pairs. It says nothing about a sound bound E(c,i) that changes from context to context, built from the same certified ingredients (A8 λ-table, L2-B score intervals, value/readout tables). The flagship theorem should be pointwise and universal, with E as an explicit, complexity-capped computable function. A8 and L2-B carry over unchanged. Proving that E is sound is a one-time symbolic proof, so no enumeration over contexts is needed.
- **The order of work:** First, oracle analysis is a mandatory GO/NO-GO for every target. That means the true-error CDF, an in-cell adversarial sup, and a float prototype of E, all on diagnostics only. Second, tighten the bottleneck with token-coupled exact minima. Third, prove soundness of E in Lean. Fourth, decide coverage on a *fresh* decision stream using an exact Clopper–Pearson bound and α-spending across at most 3 attempts. Fifth, confirm on seeds 2–4 without changing anything. Output-property theorems (certified margins, certified underweighting relative to Bayes) and a certified failure-set bound come almost free as corollaries.
- **My estimates (subjective):** pointwise soundness theorem ≈ 85–90%. Coverage E ≤ 0.5 on ≥ 80% of clean A0 pairs ≈ 35–50%. Exact kernel-proved δ over the full 63-token Pólya urn < 10% (I recommend against making it the headline). At least one main-track-worthy outcome ≈ 70%, because the fallbacks are themselves certified results.

## Key Findings

**1. X9 is a statement about the theorem shape, not about whether output-level certification is possible.** The oracle uses the empirical max inside each cell as a lower bound on any sound per-cell constant. That rules out every *(M, φ, constant-per-cell)* triple. It does not touch certificates whose bound depends on finer features of the context. Gross et al. (Jason Gross, Rajashree Agrawal, Thomas Kwa, Euan Ong, Chun Hei Yip, Alex Gibson, Soufiane Noubir and Lawrence Chan, "Compact Proofs of Model Performance via Mechanistic Interpretability," arXiv 2406.11779, which compares "102 different computer-assisted proof strategies") faced the same trade-off and handled it by changing how inputs are partitioned, not by giving up. Their cubic proof for Max-of-K enumerates "pure sequences" indexed by (t_max, t_query, t′, c), meaning max token, query token, third token and its copy count. It certifies 0.9531 ± 0.0087 mean accuracy across 151 trained models. In their Fig. 1 example the cubic proof uses 3.51×10^7 FLOPs for a 95.31% bound, against 1.41×10^14 FLOPs for 99.92% by brute force. Their more compressed sub-cubic proofs drop to 0.702 ± 0.033 at about 2^21. Proof length versus tightness is a curve, and the mechanism decides where you sit on it.

**2. The danger: a context-dependent bound can turn into "just run the network".** If E(c,i) may use anything about c, then E := |net − M| computed exactly is sound and explains nothing. Compact-proofs work answers this by making compression part of the claim. [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2024/file/90e73f3cf1a6c84c723a2e8b7fb2b2c1-Paper-Conference.pdf) Gross et al. define *unexplained dimensionality* as "the number of free parameters required to fully describe model behavior, assuming the structural assumptions of the proof are correct." [arxiv](https://arxiv.org/pdf/2406.11779) ARC's surprise accounting similarly splits total surprise into the surprise of the explanation plus the surprise remaining given the explanation. [alignment](https://www.alignment.org/blog/algzoo-uninterpreted-models-with-fewer-than-1-500-parameters/) So E must be built only from the mechanism's own read-off tables, keyed by atoms (x_{j−1}, x_j, j). Its per-context evaluation must use only scalar table lookups and O(T²) scalar operations, with no d_model-dimensional operation at evaluation time. Its description length must be reported. That keeps E inside the "read-off, not fitted" discipline.

**3. Precedent: the bottleneck is token coupling, and exact fractional minimisation fixes it.** The closest public analogue is xocelyk/induction-heads-compact-proofs: a 2-layer attention-only induction model with no LayerNorm, d_model = 32. [github](https://github.com/xocelyk/induction-heads-compact-proofs) Its v4 proof computes the exact minimum of Σ_m exp(s_m(t_m))V_m(t_m)/Σ_m exp(s_m(t_m)) over independent token choices using Dinkelbach's iteration. On seed 0 at n = 6, certified groups rose from 900 to 959 of 960. [github](https://github.com/xocelyk/induction-heads-compact-proofs) The authors' own ablation found the loss "came from letting the weights move within that range independently of the tokens," and not from boxes being too wide. [github](https://github.com/xocelyk/induction-heads-compact-proofs) This is the same pathology as the L2-B cross-term. Vertex-Softmax (2605.10974) proves the optimum of the score-box softmax problem sits at a vertex, and that it is "the tightest sound bound obtainable from score intervals alone." Anything better needs score correlations or score–value coupling. [arxiv](https://arxiv.org/abs/2605.10974) That is exactly what atom-keyed, token-coupled tables supply.

**4. Precedents for complete, all-input, output-level certification exist only for tiny models and accuracy-type claims.** A GitHub project (teal-sea/lean-checked-network, not peer-reviewed) reports a Lean-kernel-checked theorem that a trained one-layer, four-head transformer gets mod-113 addition right on all 12,769 inputs. [github](https://github.com/teal-sea/lean-checked-network/releases/tag/transformer-final-raw-evidence) [github](https://github.com/teal-sea/lean-checked-network) It uses base-2^208 packed evaluation. [github](https://github.com/teal-sea/lean-checked-network/pull/8) Wu, Jaburi, Drori & Gross (2410.07476) report "a guarantee of model accuracy that runs 3x faster than brute force and gives a >=95% accuracy bound for 45% of the models we trained" (S5). Nobody has published a kernel-checked, all-input, *mechanism-faithfulness* bound for a trained transformer with LayerNorm. That gap is the paper's novelty, and it does not require E ≤ 0.5 everywhere.

**5. Why claims must be scoped per input.** uit de Bos & Garriga-Alonso (FAR AI; "Adversarial Circuit Evaluation," 2407.15166, ICML 2024 Mechanistic Interpretability Workshop) sampled 1000 clean and 1000 corrupted inputs, 1 million pairs per task. They found that the IOI and docstring circuits "fail to behave similarly to the full model even on completely benign inputs." Average faithfulness hides failures on individual inputs. [arxiv](https://arxiv.org/html/2606.06267v1) Your D1–D6 adversarial results (logit error 2.3–3.0) are the same phenomenon. The honest definition of "fully certified" is therefore: *a certified bound for every input, small on a measured fraction of the data distribution, and large only on a certified, mechanistically characterised set.*

**6. The exact-δ Pólya-urn B&B route is mostly infeasible as a kernel headline.** Boetius, Leue & Sutter's ProbabilityBounds keeps sound anytime bounds ℓ⁽ᵗ⁾ ≤ p ≤ u⁽ᵗ⁾ by adding up probabilities of pruned branches (their Theorem 1). [researchgate](https://www.researchgate.net/publication/380935624_Probabilistic_Verification_of_Neural_Networks_using_Branch_and_Bound) It requires the probability of a hyperrectangle in closed form. On purely discrete inputs they find enumeration faster for up to 3 variables and time out at 8 variables. [arxiv](https://arxiv.org/pdf/2405.17556) A0 is not a product distribution. Prefix masses are exact rationals, but the event at position i depends on the whole i-prefix, so the tree must reach depth ≈ i (8^i cylinders). Exact marginals also need a DP over the full 8×8 count matrix, roughly 10^36 states. Exact δ is realistic only for early positions (i ≲ 7, about 8^8 ≈ 1.7·10^7 prefixes in the twin). For the rest, the sound mass statement must be statistical: a universal kernel theorem plus an exact binomial bound on fresh samples.

## Details

### A. The candidate theorems, ranked

| # | Formulation | Rigor | Achievability | Impressiveness | Role |
|---|---|---|---|---|---|
| T1 | Pointwise input-conditional: ∀c,i ‖net−M‖∞ ≤ E(c,i), E an explicit atom-table function | Universal, kernel-only | High (soundness); medium (tightness) | High | **Flagship** |
| T2 | Mass: P_{A0}[E(c,i) ≤ 0.5 on clean pairs] ≥ 0.80. Statistical lower bound for all i; exact rational for i ≤ i₀ | Universal theorem + exact binomial CI; exact for early i | Medium | High | Headline number |
| T3 | Output properties as corollaries: margins, top-successor ranking, sign and size of departure from Bayes, KL/Hellinger to M | Universal on certified sets | High given T1 | High (ties to the "underweighting" story) | Science payoff |
| T4 | Failure-set: E(c,i) ≤ g(ψ(c,i)) with g explicit and monotone in matched-key λ, N, LN σ. Optional lower-bound certificates on named bad sets | Universal (upper); per-set (lower) | Medium / low | Very high if two-sided | Explains the residual |
| T5 | Leaky mechanism M′ (certified actual layer-1 attention atoms inside the mechanism) + T1–T4 for M′ | As T1 | Medium | Medium (less compression) | Escalation rung |
| T6 | Exact kernel δ via urn B&B over all positions | Strongest | Very low | High | Do not headline |

**Lean-style statements** (dyadic weights `W`, certified tables `T`, contexts `c : Fin L → Fin 8`):

```lean
-- T1: pointwise, input-conditional faithfulness (flagship)
theorem fc_pointwise (c : Ctx) (i : Pos) (hi : i ∈ trainedPos) (y : Fin 8) :
    |netLogit W c i y - mechLogit T c i y| ≤ (epsBound T c i : ℝ)
-- epsBound : Tables → Ctx → Pos → ℚ, computable; uses only atom-keyed scalar
-- interval tables (A8 λ, L2-B score intervals, value/readout tables, LN σ bounds).

-- T3a: certified ranking
theorem fc_margin (c i y y') (h : mechLogit T c i y - mechLogit T c i y' > 2 * epsBound T c i) :
    netLogit W c i y > netLogit W c i y'
-- T3b: certified underweighting vs Bayes (log-odds of in-context successor y vs y')
theorem fc_underweight (c i y y')
    (h : bayesLogOdds c i y y' - mechLogOdds T c i y y' > 2 * epsBound T c i) :
    netLogOdds W c i y y' < bayesLogOdds c i y y'
-- T3c: distributional transfer (from existing softmax/KL/Hellinger lemmas)
theorem fc_kl (c i) : klDiv (softmax (netLogits W c i)) (softmax (mechLogits T c i)) ≤ 2 * epsBound T c i
-- T4: failure-set upper characterisation
theorem fc_failure (c i) : epsBound T c i ≤ g (ψ c i)   -- ψ = (N_c(x_i), maxλ_matched, Σλ_matched, posClass, σ̲_LN2, σ̲_LNf)
```

**Proof architecture for T1.**

1. **Key/query residual enclosure.** A8 gives A1(j→j−1) ≥ 1−λ(atom_j). The leaked mass ≤ λ lands on positions m < j whose tokens c_m are *known in the context*. The residual therefore lies in an atom polytope sharpened by those actual tokens. This is a context-specific refinement that L2-B's worst case cannot use.
2. **Pair score intervals.** These come from L2-B, keyed by (query atom, key atom), using the existing affine-numerator / Cauchy–Schwarz norm-denominator LN treatment.
3. **Attention row enclosure.** First the existing "attention-mass from score margins" lemma (cheap). Then upgrade to Vertex-Softmax's linearly many candidates after sorting, which is optimal given intervals, [arxiv](https://arxiv.org/abs/2605.10974) plus token-coupled Dinkelbach minima where values and scores share a token.
4. **Value mixture → final LN → logits.** Use the existing LN perturbation bound with a per-context σ lower bound and the softmax transfer lemmas.
5. **Comparison.** Compare with mechLogit, which is exact rational or dyadic.

Steps 1–5 are a single symbolic soundness theorem over arbitrary contexts, built on Finset sums over Fin L. **The kernel computes only the tables**: A8 (done, about 3 CPU-h), L2-B (estimated 1–5 CPU-h), and new value/readout tables. The value/readout tables have the same atom keying, about 4,032 atoms × 8 logits; my guess is 1–3 CPU-h with Kronecker-packed dot products. E is evaluated per context in the bit-identical Python twin. The kernel evaluates E only on a pre-registered audit subsample. At about 70 µs per Int op and roughly 10^5–10^6 scalar ops per context, that is about 10–60 s per context, so a 200-context audit is a few CPU-hours.

**What each theorem lets the paper claim.**

- **T1:** "For every one of the 8^63 contexts, a kernel-checked bound on the network–mechanism logit gap."
- **T1 + T2:** "…and this bound is ≤ 0.5 on ≥ X% of the data distribution (95% exact lower confidence bound; exact for positions ≤ i₀)."
- **T3:** "The network provably ranks in-context successors by count, and provably underweights in-context evidence relative to Bayes, on certified context sets." This connects to the proved representability lower bound (no logit-linear attention readout matches Bayes at two counts within δ), so the underweighting is explained, not just observed.
- **T4:** "Where the certificate is loose, it is loose for a named reason: layer-1 leak at matched keys, or on seed 2, N ≤ 1 with low final-LN σ."

### B. Diagnostics-first investigation (DIAGNOSTICS stream only)

**FC1 — Ceiling analysis, before any proof.**

- (a) *True-error CDF:* P_{A0}[‖net − M‖∞ ≤ 0.5] over clean pairs, per seed. This is the hard ceiling for T1+T2. If it is below 0.85 on seeds 0/1, T2-with-M is NO-GO and you go straight to M′ (FC5).
- (b) *In-cell adversarial sup:* for every refined partition φ′ considered, the empirical max underestimates the sup. Run hill-climb or beam search *restricted to each cell* (D1–D6 machinery) and use the adversarial max as the oracle. Refinements that only pass on random samples are not sound candidates.
- (c) *Heterogeneity decomposition:* using only the diagnostics stream, fit shallow regression trees for error within φ-cells. Candidate features:
  - number of matched keys;
  - max and sum of λ over matched keys;
  - the leak destination's token (does leaked mass land on another matched key?);
  - near-match distractors (keys with high F3 score but x_{j−1} ≠ x_i);
  - spread of matched-key positions;
  - total context length used;
  - LN2 and LN_f σ.

  Report the variance explained by each feature. This tells you which features E must track and doubles as the scientific "why" of X9.

**FC2 — Float and outward-rounded prototype of E.** Compute E on diagnostics contexts and report:
- the slack ratio E/err, as a distribution;
- the fraction of clean pairs with E ≤ 0.5;
- how the slack divides between score intervals, row enclosure, LN, and readout.

GO to Lean only if the twin's sound E reaches coverage ≥ target + 5 points on diagnostics, *and* a sample soundness check shows zero violations against exact rational evaluation. This mirrors xocelyk's `sound.py`, which checks every intermediate bound against its true minimum. [github](https://github.com/xocelyk/induction-heads-compact-proofs)

**FC3 — Mechanism ladder M → M′.** Measure random and adversarial error, plus description length (table sizes, unexplained dimensions in Gross's sense), for:
- M′₁: keys use certified *actual* layer-1 attention atoms instead of idealised previous-token attention;
- M′₂: M′₁ plus an explicit matched-key leak channel;
- M′₃: M′₂ plus a soft partial-match channel and a sink pseudo-count channel, after D'Angelo et al. (2607.02800), who find finite attention scale yields "a soft context-matching estimator" and a BOS token "induces additive pseudo-counts". [arxiv](https://arxiv.org/abs/2607.02800) [arxiv](https://arxiv.org/pdf/2610.18725)

Every rung must remain read-off (tables computed from weights, never fitted to outputs). Report the Pareto curve of ε-coverage against description length. That curve is the publishable explanation-quality evidence.

**FC4 — Mass accounting.** Exact twin enumeration of prefix masses for i ≤ i₀, where i₀ is chosen so that 8^{i₀+1} prefixes fit in the twin's budget. Beyond i₀, use statistical estimation on fresh samples.

### C. Multi-attempt protocol and statistical safeguards

- **The current decision stream is spent.** X9 inspected it. Every new attempt k draws a *fresh* DECISION stream from a seed committed in the amendments log before any FC computation (for example, SHA-256 of the commit hash of the pre-registration).
- **Attempt budget and α-spending.** At most K = 3 headline decision looks. Coverage GO requires the exact Clopper–Pearson lower bound at level α_k ≥ 0.80, with α₁ = 0.01, α₂ = 0.015, α₃ = 0.025 (Σ = 0.05, an O'Brien–Fleming-like front-loaded conservatism in Lan–DeMets spirit). [eclass.uoa.gr](https://eclass.uoa.gr/modules/document/file.php/MATH301/PracticalSession3/LanDeMets.pdf) [metricgate](https://metricgate.com/docs/lan-demets-spending-function/) The *soundness* part of every claim is deterministic (a kernel theorem). Only coverage is statistical.
- **Diagnostics reuse.** Unlimited exploration on diagnostics. Any *quantitative* threshold tuned on diagnostics is validated through a Thresholdout-style reusable holdout (Dwork, Feldman, Hardt, Pitassi, Reingold & Roth, "The reusable holdout," Science 349(6248), 2015). Moritz Hardt's 2015 slides state the guarantee as: Thresholdout "gives valid estimates for any sequence of adaptively chosen functions until n2 overfitting functions occurred". Log every query.
- **Cross-seed confirmation.** The *procedure* (table construction, E algorithm, ladder rung) is frozen on seeds 0/1. Seeds 2–4 are run once, unmodified. Report per-seed results, including the seed-2 failure mode.
- **Pre-declared ladder (no new rungs after a look):**
  - R0: T1/T2 with M, basic E.
  - R1: tightened E (Vertex-Softmax, token-coupled Dinkelbach, context-specific leak destinations).
  - R2: M′ (the highest FC3 rung that passes the description-length cap).
  - R3: pre-declared weaker threshold (ε = 0.75) reported as the coverage curve, with no GO language.
- **BLOCKED states:**
  - B1: FC1 ceiling < 0.85 for all rungs.
  - B2: the Lean soundness proof for E is not completed within the declared effort cap.
  - B3: kernel resource exhaustion (> 15 GB, or a single theorem over 2 CPU-h after chunking).
  - B4: confirmation fails on ≥ 2 of seeds 2–4.
  - B5: 3 decision looks are spent.

  Each BLOCKED state has a pre-written honest headline (section E).
- **Reporting.** Report every attempt, its α, its outcome, and all diagnostics features tried (the garden of forking paths, made public).

### D. Lean engineering

- Use `decide +kernel` only; it "adds no axiom". The kernel hands Nat.add, sub, mul, div, mod, gcd, beq, ble, land, lor, xor, shiftLeft, shiftRight and pow on literals to GMP. [mefyi](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf) Keep using Kronecker/big-Nat packing (your measured speedup is about 145×; teal-sea packs to base 2^208 with a proved `fastCheck_correct` bridge). [github](https://github.com/teal-sea/lean-checked-network/pull/8)
- Chunk tables into small theorems (A8's 1,009-theorem pattern). Kernel-certified enumerations such as the Erdős–Mollin–Walsh check below 10^14 (2609.25011) use the same chunk-then-tile architecture with a completeness lemma. [arxiv](https://arxiv.org/pdf/2609.25011)
- **Memory warning.** Kernel-mode checks of large certificate files have needed "hours and hundreds of GiB" (covering codes, 2606.09600). [arxiv](https://arxiv.org/pdf/2606.09600) LRAT-Catcher reports Lean memory of about 2.05 GB plus 0.28 GB per GB of the largest leaf. [arxiv](https://arxiv.org/pdf/2607.00815) With 15 GB RAM, cap each leaf well below about 1 GB of certificate term.
- **B&B certificates.** Check a tree rather than search for one: the untrusted search emits (cylinder, bound witness) leaves plus a coverage proof. The kernel checks each leaf and a cover lemma (the pattern LRAT-Catcher uses for cube-and-conquer: "the cubes cover every assignment is itself a checked certificate"). [arxiv](https://arxiv.org/html/2607.00815v1)
- **Dual certificates.** For any LP or Dinkelbach step, the kernel checks a dual or sign certificate, never the solver. xocelyk replaces LP values with dual bounds and certifies the ratio minimum "by a sign check at a value slightly below the floating-point estimate." [github](https://github.com/xocelyk/induction-heads-compact-proofs) [github](https://github.com/xocelyk/induction-heads-compact-proofs)

### E. Outcomes, probabilities and headlines

All probabilities below are my subjective estimates, not measured quantities.

| Outcome | P (subjective) | Headline |
|---|---|---|
| T1 + T2 GO with M (+T3, T4 upper) | 35–50% | "A fully certified circuit: a kernel-checked network-vs-mechanism logit bound for all 8^63 contexts, ≤ 0.5 on ≥ 80% of the data distribution, loose only where layer-1 leaks at matched keys" |
| GO only at R2 (M′) | +10–15% | Same, with "leaky mechanism" and an explicit compression-vs-faithfulness Pareto curve |
| T1 sound but coverage < 80% (R3) | 20–25% | "Certified per-input faithfulness with certified failure modes": the coverage curve, T3 properties on certified subsets, and X9 as an impossibility theorem for per-cell certification |
| BLOCKED at B2/B3 | ~10% | Internal certificates (A8, L2-B) + X9 NO-GO + oracle methodology: a solid methods/negative-result paper, more likely a workshop/TMLR than a main track |

## Recommendations

1. **Retire the L2-C shape. Do not refine φ.** A finer φ with constants per cell is still limited by the in-cell adversarial sup, and the cell count explodes.
2. **Run FC1 first** (true-error CDF and in-cell adversarial sup). It decides in hours whether T2-with-M is possible at all.
3. **Make E a complexity-capped, atom-table function** and report its description length. This is the line between an explanation and a forward pass.
4. **Invest the tightening effort in token coupling** (Dinkelbach and Vertex-Softmax), not in finer boxes. Both xocelyk's ablation and Vertex-Softmax's optimality theorem point there.
5. **Treat T6 (exact δ) as a side result for early positions only.** The statistical coverage statement is sound and standard, and it is honest about what the kernel proves.
6. **Paste-ready agent prompt:**

```text
PHASE FC (Fully-Certified output level). Labels FC0–FC9; do not reuse A1–A10, L2-B, L2-C, L2-W, X1–X9.
RULES (unchanged): pre-register before computing; mechanism is read-off from weights, never fitted to outputs;
every deviation goes in AMENDMENTS.md; decide +kernel only; no sorry / new axioms / native_decide / ofReduceBool;
Comparator two-kernel (Lean + nanoda) on every theorem; Python twin uses arbitrary-precision integers and agrees
bit-for-bit with every Lean checker; one task per commit; DIAGNOSTICS vs DECISION streams strictly separated;
stop only at DONE or BLOCKED(Bk) with a written report.
FC0  Pre-register: T1–T5 statements (as in plan), E complexity cap (atom-keyed scalar tables, no d_model ops at
     evaluation, O(T^2) per context), rungs R0–R3, alpha_k = 0.01/0.015/0.025, K=3 looks, BLOCKED B1–B5,
     fresh DECISION seed = SHA-256(commit of this pre-registration). Seeds 0/1 develop; 2–4 confirm only.
FC1  DIAGNOSTICS: true-error CDF per seed; in-cell adversarial sup for any partition examined; heterogeneity trees.
     NO-GO for R0/R1 if ceiling < 0.85 -> skip to FC3 rung selection.
FC2  Float + outward-rounded twin prototype of E; slack decomposition; soundness check vs exact rationals (0 violations
     required). GO to Lean iff coverage >= target+0.05 on DIAGNOSTICS.
FC3  Mechanism ladder M, M'1, M'2, M'3 (read-off only); report error + description length Pareto.
FC4  Lean: generic soundness theorem fc_pointwise for the E algorithm (symbolic, no enumeration).
FC5  Lean: new value/readout tables, chunked; Kronecker packing; per-leaf memory < 1 GB.
FC6  DECISION look k: fresh stream; Clopper–Pearson lower bound at alpha_k on clean-pair coverage of E <= 0.5;
     exact masses for positions <= i0 in twin. Record look in AMENDMENTS.md.
FC7  Corollaries fc_margin, fc_underweight, fc_kl from existing transfer lemmas.
FC8  fc_failure (upper); optional lower-bound certificates on named failure sets.
FC9  Frozen procedure on seeds 2–4, single run; kernel audit of E on 200 pre-registered contexts per seed; report all attempts.
```

## Caveats

- **Unmeasured ceiling.** The 35–50% estimate rests on the unmeasured true-error CDF. A mean error of 0.10–0.12 is compatible with a heavy tail. FC1 can move this estimate substantially in either direction.
- **Proof engineering is the critical path.** The symbolic Lean soundness proof for a Vertex-Softmax/Dinkelbach-based E is new work. A cheaper fallback is the existing margin-based attention-mass lemma, at the cost of tightness.
- **Source quality.**
  - Several cited works are 2026 arXiv preprints and not peer-reviewed: Vertex-Softmax, CPZ 2609.26112, D'Angelo et al., the crosscoder compact-proofs paper, ZonoGPT, LRAT-Catcher.
  - teal-sea and xocelyk are GitHub repositories. xocelyk states that its interval code's correctness "is tested, not machine-checked". [github](https://github.com/xocelyk/induction-heads-compact-proofs)
  - The GMP-acceleration list comes from a celestial-mechanics Lean paper hosted on a third-party site. [mefyi](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf)
  - The Boetius et al. arXiv version I read is titled "Probabilistic Verification of Neural Networks using Branch and Bound"; [arxiv](https://arxiv.org/pdf/2405.17556) the ICML 2025 camera-ready may number its theorems differently. [github](https://github.com/sen-uni-kn/probspecs) [researchgate](https://www.researchgate.net/publication/380935624_Probabilistic_Verification_of_Neural_Networks_using_Branch_and_Bound)
- **Compression is still an open problem.** Gross et al. warn about "compounding structureless errors" and write in §5.3: "We speculate that in many cases, there is no short human-interpretable description for why random noise or approximation errors do not compound across layers of neural networks." If E's slack is dominated by such noise, the description-length cap and tightness will conflict. That is a finding to report, not hide.