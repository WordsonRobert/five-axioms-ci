# Locking In: A Lean-Complete, Weight-Level Explanation of a Small Markov-ICL Transformer — Research Synthesis, Plan, and Agent Prompt

The right plan is to stop fitting surrogates and instead prove, in Lean with kernel-only computation, that a specific small trained attention-only transformer's next-token logits are within an explicit ε of a weight-read-off mechanistic formula (previous-token head → induction head with finite match sharpness, positional bias and sink, followed by a logit-linear readout) for every context up to length T — and then prove that this formula, as an algebraic fact, must undercount in-context evidence relative to the Dirichlet Bayes predictor. Nothing I found already does this end-to-end; the closest work is either not machine-checked, restricted to finite prompt sets, or about hand-constructed weights.

## TL;DR

- **New thesis:** "The trained network *is* (within a Lean-proved ε, for all contexts) a two-head statistical induction circuit with read-off parameters (β, positional bias, sink, readout gain), and that circuit provably cannot represent the Dirichlet posterior predictive — the measured 0.92 underweighting is a consequence of those read-off parameters." This replaces the failed "five axioms, zero fitted parameters" thesis and the global convex-readout surrogate.
- **Feasibility comes from structure, not enumeration:** even a shrunk model (K=4, T=32) has 4^32 ≈ 1.8×10^19 contexts, so the proof must be a Gross-et-al.-style compact proof: factor attention scores into an exact mechanistic part plus bounded residual, check small rational tables with `decide +kernel` over GMP-accelerated Nat literals, and lift with a once-proved soundness theorem. Tier 1 targets a no-LayerNorm, one-head-per-layer, attention-only model at K=4, T=32, d_model=16; Tier 2 scales to the existing A0 setting (K=8, T=64).
- **Novelty risk is low-to-moderate:** no located work combines kernel-checked (no `native_decide`), input-universal, trained-softmax-transformer, full-distribution ε-bounds against a mechanistic formula. The nearest neighbours are compact proofs on Max-of-K (Python-checked), an induction-head compact-proof repo (Python interval arithmetic, "tested, not machine-checked"), SMT-verified sparsemax circuits on 1,280 fixed prompts, and TorchLean (floats opaque to the kernel, no transformer verified). [arxiv](https://arxiv.org/html/2602.22631v1) [github](https://github.com/xocelyk/induction-heads-compact-proofs) [robertj1](https://www.robertj1.com/ai4science/verifiable-transformer-checkpoint/) [arxiv](https://arxiv.org/pdf/2406.11779)

## Key Findings

### 1. What "complete explanation" has meant so far — and why none of it is what you want

- **Compact proofs (Gross, Agrawal, Kwa, Ong, Yip, Gibson, Noubir, Chan; NeurIPS 2024, arXiv 2406.11779)** formally lower-bound accuracy of one-layer attention-only transformers on Max-of-K, across 151 random seeds and four values of K, with 102 computer-assisted proof strategies traded off by length vs tightness. [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2024/file/90e73f3cf1a6c84c723a2e8b7fb2b2c1-Paper-Conference.pdf) [catalyzex](https://www.catalyzex.com/author/Jason%20Gross) [arxiv](https://arxiv.org/pdf/2406.11779) [arxiv](https://arxiv.org/abs/2406.11779) Their key negative finding is directly relevant: they "identify compounding structureless errors as a key challenge for using mechanistic interpretability to generate compact proofs on model performance", and they could not significantly compact the OV-circuit part of the proof. They bound *accuracy*, not the output distribution, and the proofs are computer-assisted in Python, not in a proof assistant.
- **Group operations (Wu, Jaburi, Drori, Gross; ICLR 2025, arXiv 2410.07476)** unify prior explanations (ρ-set circuits, bi-equivariance) and turn them into a compact proof that, in the authors' words, "runs 3x faster than brute force" and gives a ≥95% accuracy bound for 45% of trained models; previous explanations alone gave no non-vacuous bounds. Again: accuracy, finite input space (|S5|² = 14,400 pairs), not Lean. [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/towards-a-unified-and-verified-understanding-of-group-operation-networks/wrk_ef3c556294c4a7c753f393dab95f1591)
- **Modular addition without black boxes (Yip, Agrawal, Chan, Gross; ICLR 2025, arXiv 2412.03773)** is the first rigorous compression of a nonlinear MLP (a quadrature-scheme interpretation of the "pizza" model's ReLU layer), targeting a non-vacuous bound in time linear in the circuit's parameter count. [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/modular-addition-without-black-boxes-compressing-explanations-of-mlps-that/wrk_686a7ad0ff4b881bd9be4785535ebddb) [chanlawrence](https://chanlawrence.me/publication/yip-2024-modular/) Lesson for you: MLPs are compressible only when you find the right analytic identity — a strong argument for keeping Tier 1 attention-only.
- **Crosscoder compact proofs (arXiv 2606.09940)** explicitly say "we do not expect to be able to give a non-vacuous bound on performance" and that for attention they "have not reached the stage of being able to write down a complete proof" — the frontier is still toy-scale. [arxiv](https://arxiv.org/pdf/2606.09940)
- **Heuristic arguments / surprise accounting (ARC; founded in Christiano, Neyman, Xu, "Formalizing the presumption of independence", arXiv 2211.06738, which introduces "the concept of a heuristic estimator as a potential formalization of this type of defeasible reasoning")** and **causal scrubbing (Redwood)** are the relaxations that people turn to *because* worst-case proofs are hard. They give you vocabulary (explanation quality as compression), but they are not what you want: you want a proof.

### 2. Markov-chain ICL theory: the mechanism is known, the specific trained weights are not explained

- Edelman et al. (NeurIPS 2024, arXiv 2402.11004) show 2-layer attention-only transformers form "statistical induction heads" that, in their words, lead to "performance approaching that of the Bayes-optimal predictor", after a unigram phase (their setting: 2–3 states, uniform Dirichlet prior, sequence length 100, hidden dim 16).
- Nichani, Damian, Lee (ICML 2024, arXiv 2402.14735) prove that "when the sequences are generated from in-context Markov chains, we prove that transformers learn an induction head" on a simplified two-layer transformer, because the gradient of the attention matrix encodes the mutual information between tokens.
- Chen, Sheen, Wang, Yang (NeurIPS 2024, arXiv 2409.10559) prove gradient flow converges to a generalized induction head where the first layer copies and an FFN-with-normalization acts as selector. [arxiv](https://arxiv.org/html/2409.10559) [papers.nips.cc](https://papers.nips.cc/paper_files/paper/2024/hash/7aae9e3ec211249e05bd07271a6b1441-Abstract-Conference.html)
- Makkuva et al. (ICLR 2025, arXiv 2402.04161) characterize single-layer loss landscapes (unigram bad local minima vs bigram global minima); Rajaraman et al. (NeurIPS 2024, arXiv 2407.17686) show constant depth suffices with layer normalization; Ekbote et al. (NeurIPS 2025, arXiv 2508.07208) prove a two-layer single-head transformer can represent any conditional k-gram, while one layer cannot efficiently. [mlanthology](https://mlanthology.org/neurips/2024/rajaraman2024neurips-transformers/) [mlanthology](https://mlanthology.org/iclr/2025/makkuva2025iclr-attention/) [arxiv](https://arxiv.org/abs/2508.07208)
- **Feder & Urbanke (arXiv 2610.18725, preprint)** is the single most relevant theory paper for your departure finding: informed Bayes "decomposes into sufficient statistics that attention selects and accumulates and an estimator, fixed by the prior, that the feed-forward network learns", and small transformers reach gaps "below 0.01 bits per token for the largest models". [hypepaper](https://hypepaper.app/papers/425cb1a6-d48c-4029-ae41-5dc74d8e0946) [arxiv](https://arxiv.org/abs/2610.18725) Read with your data: an *attention-only* network has no feed-forward estimator, so its readout of accumulated statistics is forced to be logit-linear — exactly where a systematic departure from (N(s,y)+αQ)/(N+α) is expected. This is a hypothesis, not their result, and the plan treats it as such.
- Wurgaft et al. (NeurIPS 2025, arXiv 2506.17859) predict *behavioural* strategy transitions "without assuming access to its weights"; your reimplementation explained ~2% of the departure, consistent with the departure being architectural rather than a memorization/generalization interpolation. [openreview](https://openreview.net/forum?id=bBUUOQI0N6)

All of these are statements about *constructions that exist* or *idealized training dynamics*. None explains the specific weights of a specific trained checkpoint, and none is machine-checked against them.

### 3. Verified numerics in Lean 4: the toolchain is now adequate, with sharp edges

- **Kernel arithmetic:** Lean's kernel reduces `Nat.add/sub/mul/div/mod/gcd/beq/ble/land/lor/xor/shiftLeft/shiftRight/pow` on literals via GMP; `decide +kernel` "adds no axiom", whereas `native_decide` trusts the compiler. [github](https://github.com/gersh/transformer-oracle/blob/main/docs/auditing-lean-native-decide.md) [arxiv](https://arxiv.org/pdf/2609.25011) [arxiv](https://arxiv.org/pdf/2611.37210) Reported costs: roughly 10 µs per ordinary reduction step (4CT port), about 1.6×10⁴ ops/s for a reflected Gaussian elimination under `decide +kernel` vs 6.4×10⁶ ops/s under `native_decide`, and 66–95 s for `decide` on two equal 1,024-element `Array Nat` literals because arrays are lists to the kernel. [github](https://github.com/alpaylan/lean-kernel-fast) [github](https://github.com/gomeshun/4ct) [github](https://github.com/unitaryfoundation/stabrank/pull/101) [mefyi](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf) Design consequence: pack tables into large Nat literals (Kronecker/bit-packing, as used in lean4 issue #16639 and the 4CT port), avoid `Array`, chunk certificates into many small theorems. [github](https://github.com/leanprover/lean4/issues/16639)
- **Precedents for kernel-checked numerical certificates:** the Erdős 647 exclusion certificate (arXiv 2608.17880) uses structural recursion with "GMP-arithmetic on literals plus list traversal", ~40 s per chunk; a celestial-mechanics computer-assisted proof re-checked with nanoda; and the "Muon can fail silently" paper (arXiv 2612.08388) enters binary64 training values as rationals and comparator-checks 21 results — the same trust machinery your repo already has. [arxiv](https://arxiv.org/pdf/2612.08388) [mefyi](https://www.mefyi.com/papers/lean4body-formal-verification/lean4body-formal-verification.pdf) [arxiv](https://arxiv.org/pdf/2608.17880)
- **Interval libraries:** LeanCert (kernel mode via `decide +kernel`, rational/dyadic/affine intervals), realfp (binary64 directed rounding, kernel-checked by default, targets Lean/Mathlib v4.36.0), FloatLib (arXiv 2609.19352; `float_decide`, `interval`, `roundoff` tactics; kernel-layer rewrites give 44–88× speedups over plain `decide +kernel`), and lean-interval-bounds (Taylor–Lagrange `approx` for exp/log). [github](https://github.com/alerad/leancert) [github](https://github.com/schlafly1/realfp) [github](https://github.com/peti12352/lean-interval-bounds) [arxiv](https://arxiv.org/abs/2609.19352) [arxiv](https://arxiv.org/pdf/2609.19352) Mathlib itself supplies `Real.exp_bound` (|exp x − Σ_{m<n} x^m/m!| ≤ |x|^n·(n+1)/(n!·n) for |x| ≤ 1) and `Real.exp_bound'`, which suffice to build a small in-repo exp-interval checker with argument reduction exp(x) = exp(x/2^k)^(2^k). [leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/Exponential.html)
- **Trust-boundary warning:** several "Lean-verified neural network" papers keep the numerics outside the kernel — the water-waves PINN paper (arXiv 2611.07395) states "Lean does not independently reproduce the Arb computation", and TorchLean treats runtime floats as "opaque to the kernel". [arxiv](https://arxiv.org/abs/2602.22631) [arxiv](https://arxiv.org/html/2602.22631v1) [bytez](https://bytez.com/docs/arxiv/2611.07395/paper) Your gates must forbid this pattern.

### 4. Gap and novelty assessment

No located source combines all four of: (i) kernel-checked with no `native_decide`/`ofReduceBool`; (ii) universally quantified over all contexts up to length T; (iii) about a specific *trained* softmax transformer; (iv) an ε-bound on the full next-token distribution against an explicit mechanistic formula. Nearest items:

| Work | Model | What is proved | Domain | Checker | Full distribution? |
|---|---|---|---|---|---|
| Gross et al. 2406.11779 | 1-layer attn-only, Max-of-K | accuracy lower bound | all inputs | Python computer-assisted | No [arxiv](https://arxiv.org/pdf/2406.11779) |
| Wu et al. 2410.07476 | 1-hidden-layer MLP, S5 | accuracy bound | all 14,400 pairs | Python | No [lacuna.tiptreesystems.com](https://lacuna.tiptreesystems.com/work/towards-a-unified-and-verified-understanding-of-group-operation-networks/wrk_ef3c556294c4a7c753f393dab95f1591) |
| xocelyk induction-heads-compact-proofs (GitHub) | 2-layer attn-only, d=32, vocab 16, length 6–8 | logit-margin accuracy bound | all inputs | Python intervals; "tested, not machine-checked" | No [github](https://github.com/xocelyk/induction-heads-compact-proofs) [github](https://github.com/xocelyk/induction-heads-compact-proofs) |
| Somani 2605.24033 | sparsemax GPT-2-scale, program heads | equivalence/invariance for 2-token argmax | 1,280 fixed prompts | Z3 + exact rationals | No [arxiv](https://arxiv.org/pdf/2605.24033) [robertj1](https://www.robertj1.com/ai4science/verifiable-transformer-checkpoint/) |
| TorchLean 2602.22631 | MLPs (no transformer verified) | robustness via IBP/CROWN | ε-balls | Lean with trusted floats | No [arxiv](https://arxiv.org/abs/2602.22631) [arxiv](https://arxiv.org/html/2602.22631v1) |
| Hadad et al. 2602.16823 | vision nets | circuit-vs-model δ | ℓp balls | α,β-CROWN + MaxSAT | No [arxiv](https://arxiv.org/pdf/2602.16823) |
| "Transformers are Bayesian Networks" 2603.17063 | hand-constructed weights | exact BP | all inputs | Lean | Yes, but not trained [arxiv](https://arxiv.org/html/2603.17063v1) |
| **This plan** | trained 2-layer attn-only, Markov ICL | logit ε to mechanistic formula + Bayes-departure theorem | all contexts ≤ T | Lean kernel only | **Yes** |

Main risks: a TorchLean follow-up adding verified softmax attention; the compact-proofs group moving to Lean; unpublished work. Mitigation is the scientific payload — the Bayes-departure and representability theorems — which no verification-only paper will have.

## Details: The Plan

### A. Target models and why

| ID | Role | K | T | d_model | Arch | Contexts | Layer-1 score table (KT)² | Notes |
|---|---|---|---|---|---|---|---|---|
| M-S | Tier 1 target | 4 | 32 | 16 | 2L attn-only, 1 head/layer, no LayerNorm, learned pos-emb, untied unembed | 4^32 ≈ 1.8×10^19 | 16,384 | kernel-tractable |
| M-A0 | Tier 2 target | 8 | 64 | 32 | same as M-S | 8^64 = 2^192 | 262,144 | the setting with S=0.0047, w≈0.92 |
| M-1L | ablation | as M-S | | | 1 layer | | | Edelman et al. report a 1-layer transformer "fails to undergo a phase transition or converge to the right solution" |
| M-MLP | ablation / Tier 3 | as M-S | | | 2L attn+MLP | | | predicted to shrink the departure |

Justification:
- **No LayerNorm** removes the only non-attention nonlinearity; the residual stream is then exactly linear in attention outputs, so all error propagation is through two softmaxes.
- **One head per layer** makes the mechanism identifiable (previous-token head in layer 1, induction head in layer 2) and keeps the OV analysis to a K×K matrix per head.
- **Brute force is impossible even for M-S**, so the proof must be structural; the table sizes above are the compact-proof working sets. For layer 2, a full (query-state × key-state) table over (x_{j-1}, x_j, j) states is (K²T)² = 262,144 entries for M-S and ~1.7×10^7 for M-A0 — the factorized proof below avoids this.
- **M-S must reproduce the phenomenon first:** acceptance for M-S as a target requires that it departs from Bayes in the same direction as M-A0 (w(N) < N/(N+α) with a seed-stable ratio). If it does not, the agent changes (K, T, α) within a pre-declared grid before any Lean work on it.

### B. What "complete explanation" means formally

Let θ be the trained weights exported as exact dyadic rationals (float32 values are exactly dyadic, so this is the actual checkpoint, not an approximation). Let `net θ c i : Fin K → ℝ` be the exact real-arithmetic logits at position i of context c. The mechanistic model, with parameters **read off** θ by pre-registered formulas (never fitted to outputs):

- Layer 1 (previous-token head): attention of position i concentrates on i−1; residual after layer 1 at j ≈ E[x_j] + P[j] + OV₁E[x_{j−1}].
- Layer 2 (induction head) scores: s_{ij} = β·[x_{j−1} = x_i] + p(i, j) + σ·[j = 0] (match sharpness β, positional bias p, sink σ).
- Attention weights a_{ij} = softmax_j(s_{ij}) over j ≤ i.
- Logits: `M θ̂ c i y = D[x_i, y] + Σ_j a_{ij} · V[x_j, y]`, with D (direct path, K×K) and V (OV-unembed, K×K) read off θ.

That is about 2K² + T² + 2 interpretable numbers (exactly computable from θ), versus the full parameter count.

**Main theorem (Tier 1):** for all contexts c of length ≤ T and all positions i, ‖net θ c i − M θ̂ c i‖_∞ ≤ ε(c, i), where ε is an explicit, computable function (e.g., depending on the in-context count N_c(x_i)). A general lemma then gives distribution-level bounds: max-log-ratio of the softmaxes ≤ 2ε, hence KL ≤ 2ε and TV ≤ e^{2ε} − 1. Working in logit space avoids verified log computations entirely.

**Bayes-departure theorem (Tier 1, algebraic):** define the effective count weight w_M(N) of M (the coefficient on the in-context frequency when written against the Bayes form). Prove an exact closed form for w_M(N) in terms of (β, p, σ, D, V), and, with interval enclosures of the read-off parameters, prove that w_M(N) lies in an explicit interval for each N in [5, T]. The measured network ratio ≈ 0.92 is then *explained* if that interval contains it, and the Hellinger departure S of the network is bounded by S(M) ± a term in ε. Pre-register the competing hypotheses for where the underweighting comes from: (H1) leakage of attention to non-matching positions at finite β, which mixes unigram frequencies into the induction output; (H2) logit-linear readout saturation (softmax of γ·frequency cannot reproduce (N(s,y)+αQ)/(N+α)); (H3) recency bias in p(i, j). The theorem decomposes w_M into these three terms, and the paper reports which dominates.

**Representability lower bound (Tier 2):** for the class of predictors softmax(A(s) + γ·v), where v is any attention-weighted average of one-hot tokens, prove there exist two explicit contexts (e.g., N=1 and N=N₀ occurrences of s with all transitions to one y) on which no (A, γ) matches p* in max-log-ratio better than δ(α, K) > 0, with δ explicit. This upgrades your existing "probability features cannot represent p*" counterexample into a quantitative theorem saying *every* attention-only network of this shape must misweight counts somewhere — the departure is forced, not a training accident.

### C. Tiered theorem list (Lean-style sketches)

**Tier 1 — must be fully DONE, Comparator-accepted, axioms ⊆ {propext, Classical.choice, Quot.sound}:**

1. `Net.spec` — exact semantics: `def logits (θ : Weights ℚ) (c : Ctx K T) (i : Fin T) : Fin K → ℚ` plus real-valued `attn` via `Real.exp`; lemma `logits_real_eq` connecting the ℚ-skeleton and ℝ-semantics.
2. `ExpInterval.sound` — `∀ q : ℚ, ∀ k n, expLo q k n ≤ Real.exp q ∧ Real.exp q ≤ expHi q k n` (from `Real.exp_bound'`, `Real.add_one_le_exp`, squaring).
3. `softmax_logratio_le` — if ‖u − v‖_∞ ≤ ε then |log softmax u − log softmax v| ≤ 2ε pointwise; plus the KL and TV corollaries.
4. `attn_mass_bound` — if s_{i,i−1} − s_{ij} ≥ g for all j ≠ i−1 then attention mass off i−1 ≤ (i−1)·e^{−g} (and the matching version for groups of positions).
5. `Cert.check_sound` — `checkCert θ cert = true → ∀ c i, ‖logits θ c i − mech (readoff θ) c i‖_∞ ≤ eps cert c i`, where `checkCert` is structurally recursive over packed-Nat tables.
6. `MS.explained` — `∀ c i, ‖logits θ_MS c i − mech (readoff θ_MS) c i‖_∞ ≤ eps_MS c i`, proved by `Cert.check_sound` and `decide +kernel` on chunked certificates.
7. `MS.eps_small` — explicit numeric bound: `∀ c i, eps_MS c i ≤ ε_target` (and, separately, the empirical-ε comparison reported in the paper).
8. `mech.weight_closed_form` — exact formula for w_M(N) with the H1/H2/H3 decomposition.
9. `MS.underweights` — `∀ N ∈ [5, T], w_M(N) ∈ [lo N, hi N]` with `hi N < N/(N+α)`, via interval enclosures of the read-off parameters.
10. `MS.net_underweights` — combining 6 and 9: the *network's* effective count weight is in [lo N − η, hi N + η], with η explicit from ε.

**Tier 2 — strong:**

11. `class_lower_bound` — representability lower bound δ(α, K) for logit-linear attention readouts.
12. `A0.explained` / `A0.underweights` — Tier 1 items 6–10 for M-A0 (K=8, T=64).
13. `Hellinger_transfer` — bound S(net) in terms of S(M) and ε, giving a proved interval that contains (or refutes) the measured S = 0.0047.
14. `proof_length_curve` — for M-S, at least three certificate granularities (fully factorized, regime-split, brute-force-table on layer 1) with checked ε and measured kernel time; this is the compact-proofs-style length-vs-tightness curve.

**Tier 3 — moonshot:**

15. `readout_class_optimal` — conditional on read-off attention parameters, the network's (D, V) are within a certified distance of the class-optimal convex readout on the training objective (reuses your proved unique-minimiser and iterate-certificate ‖W − W*‖ ≤ ‖∇obj‖/λ theorems). This is "why training lands there".
16. `MLP.explained` — explanation and departure theorem for M-MLP, testing the Feder–Urbanke-motivated prediction that the FFN implements the prior-fixed estimator and shrinks the departure.
17. `1L.cannot` — for M-1L, a proved upper bound on in-context count sensitivity (one layer cannot form the induction mechanism at this width), matching Ekbote et al.'s representation separation.

**Proof strategy for item 6.** (a) *Layer 1:* the score for query (x_i, i) and key (x_j, j) is a bilinear form in (E + P); bound the worst case over tokens at each position independently to get a margin g₁(i) for i−1; the leaked mass is bounded by `attn_mass_bound`; propagate the leaked residual through OV₁ via operator-norm bounds computed in exact rationals. (b) *Layer 2:* decompose the score into exact mechanistic terms (β·match + p(i, j) + σ) plus cross terms (token × position, leaked layer-1 residual) whose sup-norm ρ is bounded by K×K and T×T tables; because M already contains β, p and σ exactly, only ρ and the leaked residual enter ε. Ratios of attention weights perturb by at most e^{2ρ}, giving a logit error bound in terms of max|V|. (c) *Symmetry:* if the trained D/V are approximately equivariant under token permutations, use this only as a heuristic for choosing tables; the proof must not assume symmetry the weights do not have. (d) *Regime split:* where ε(c) is too loose (e.g., N=0 contexts where the sink dominates), case-split on N_c(x_i) ∈ {0, 1, ≥2} and prove separate certificates.

**Lean engineering.** An in-repo minimal kernel-friendly stack (dyadic numbers as (Int mantissa, Nat exponent), packed-Nat tables, structurally recursive checkers, exp enclosures from Mathlib's Taylor bounds) rather than depending on external libraries whose Mathlib versions (realfp targets v4.36.0; LeanCert has v4.34.0 releases) differ from the repo's pinned toolchain. [github](https://github.com/schlafly1/realfp) [github](https://github.com/alerad/leancert/releases/tag/v4.34.0) External libraries may be vendored for ideas, not imported, unless they build cleanly on the repo toolchain and pass the gates.

### D. Empirical side

1. **Train:** M-S and M-A0 on CPU, 5 seeds each, AdamW, fixed recipe; select the checkpoint by a pre-registered rule (last checkpoint after loss plateau), never by explainability.
2. **Read-off:** compute (β, p, σ, D, V) by pre-registered formulas from θ (e.g., β as the mean diagonal-minus-off-diagonal of the K×K token block of the composed layer-2 QK circuit through OV₁). No gradient fitting to network outputs.
3. **Measure ε before proving:** evaluate max |net − M| on (i) 10⁶ random A0 contexts, (ii) adversarial contexts from hill-climbing/beam search over token sequences maximising the error, (iii) structured extremes (constant sequences, alternating, N=0 contexts). The certificate target ε_target is set at 2× the adversarial maximum; if the proved ε exceeds it, the escalation ladder applies.
4. **Explain the departure:** compute w_M(N) and S(M) analytically from the read-off parameters and compare to network-measured w(N) ≈ 0.92 and S = 0.0047; report the H1/H2/H3 decomposition. The explanation succeeds empirically if M reproduces ≥ 80% of the network's Hellinger departure from Bayes (in contrast to the ~2% of the Wurgaft reimplementation and the E ≈ −0.5 of the readout variants).
5. **Ablations:** M-1L (Edelman et al. report that a 1-layer transformer "fails to undergo a phase transition or converge to the right solution"; predicted here: no induction mechanism, large departure), M-MLP (predicted: smaller departure), and d_model ∈ {8, 16, 32} (predicted: ε and β trend with width).
6. **Size choice:** before proving, run the Python twin of the certificate checker and measure (#table entries, bit-lengths); the kernel-cost model (≈1.6×10⁴ structured ops/s; GMP literal ops cheap) must predict per-chunk kernel time under a fixed ceiling, else shrink chunk size or model. [github](https://github.com/unitaryfoundation/stabrank/pull/101)

### E. Comparison with prior art

| | Gross et al. compact proofs | Nanda/Zhong modular addition | Wu et al. group ops | Nichani et al. / Edelman et al. | Wurgaft et al. | **This plan** |
|---|---|---|---|---|---|---|
| Object | trained Max-of-K transformers | trained modular-addition nets | trained S5 networks | idealized/constructed transformers | behaviour of trained transformers | one specific trained Markov-ICL transformer |
| Claim | accuracy lower bound | mechanism (Fourier / clock vs pizza) | accuracy bound via unified mechanism | training dynamics / representation | strategy-weighting predicts outputs | full logit-level ε for every context + Bayes-departure theorem |
| Checked by | Python computer assistance | empirical ablation | Python | paper proofs | empirical fit | Lean kernel (no native code) |
| Explains a departure from optimality? | no | no | no | no | partially (behavioural) | yes, as theorems in read-off parameters |
| Input space | finite, enumerable | finite | finite | n/a | sampled | 4^32 to 8^64, handled structurally |

## Recommendations

1. **Retire the old thesis explicitly** and keep its Lean results as infrastructure (unique minimiser, iterate certificate, softmax Lipschitz, probability-vs-log counterexample) — several feed Tier 2/3 directly.
2. **Do M-S first and finish it completely** (items 1–10) before touching M-A0. A fully closed Tier 1 on M-S is already a strong main-track paper if it also explains the departure; M-A0 is the upgrade.
3. **Prove in logit space, never with verified logs.**
4. **Make "read-off, not fitted" non-negotiable** — it is what makes this an explanation rather than another surrogate.
5. **Let the escalation ladder, not taste, decide shrinking** — shrinking must be pre-declared and logged.

## Caveats

- Several key sources are 2026 preprints or GitHub repositories (FloatLib, Feder & Urbanke, kernel-throughput numbers, lean4 issue #16639); throughput numbers are machine-dependent.
- The ε-theorem is about exact real arithmetic with the exported dyadic weights, not float32 execution; a float-vs-real gap theorem is optional (FloatLib-style) and should be stated as such in the paper.
- H1/H2/H3 are hypotheses. It is possible that the read-off M does not reproduce the 0.92 ratio; then the honest result is "the network is explained to ε, and the departure lives in the residual", which the plan surfaces as a pre-registered negative outcome rather than hiding.
- Novelty assessment is based on a bounded search; absence of evidence is not proof of absence.

---

## The Agent Prompt (paste-ready)

```
ROLE
You are the autonomous research engineer for the five-axioms repository (Lean 4 / Mathlib v4.37.1,
Comparator statement freezing with Lean + nanoda kernels, gates, pre-registration machinery, Python
package `fiveax`). You work without asking questions. You decide using the DECISION RULES below.
You stop only when every task in the DAG is DONE or BLOCKED (after the escalation ladder).

MISSION (new thesis — replaces the old one)
Produce a complete, Lean-kernel-verified mathematical explanation of a specific small trained
transformer on the A0 Markov-ICL task:
  (1) For EVERY context of length ≤ T and EVERY position, the network's exact logits are within an
      explicit ε of a mechanistic formula M whose parameters are READ OFF the trained weights by
      pre-registered formulas (never fitted to outputs).
  (2) M provably underweights in-context counts relative to the Dirichlet Bayes predictor, with an
      exact closed form for its effective count weight w_M(N), decomposed into
      H1 (finite-β leakage), H2 (logit-linear readout), H3 (recency bias).
  (3) The network itself inherits the departure (via ε), and (Tier 2) no logit-linear
      attention readout can avoid it (representability lower bound).
All Lean work for Tier 1 must be finished: no sorry, no admit, no new axioms, no native_decide,
no Lean.ofReduceBool / ofReduceNat, no implemented_by/extern/unsafe in anything a frozen theorem
depends on. `decide +kernel` is allowed. `#print axioms` of every frozen theorem must be a subset
of {propext, Classical.choice, Quot.sound}.

PHASE 0 — RETIRE THE OLD THESIS (one commit each)
T0.1  Write docs/RETIRED_THESIS.md: the five-axioms zero-parameter thesis FAILED (S=0.0047, 2.4× seed
      noise, w≈0.92 for N≥5, readout E≈−0.5, Wurgaft reimplementation ~2%, LOO Spearman 0.14).
      Keep all existing frozen theorems; mark them "infrastructure". Do not delete or weaken them.
T0.2  Write prereg/EXPLAIN_PREREG.md before any new training: target models, read-off formulas,
      checkpoint selection rule, ε_target rule, H1/H2/H3, success/failure criteria below.
      Hash it into the bundle. Later changes go to AMENDMENTS.md with reason and diff; never silent.

PHASE E — EMPIRICAL (Python, CPU)
E1  Train M-S: K=4, T=32, α=4, Q as in A0, 2 layers, 1 head/layer, attention-only, NO LayerNorm,
    learned positional embeddings, untied unembedding, d_model=16. 5 seeds. Pre-registered recipe.
    Gate: M-S must show w(N) < N/(N+α) for N≥5 in all seeds, same sign as A0. If not, move along the
    pre-declared grid (K∈{4,6}, T∈{24,32,48}, d∈{16,24}) in listed order; log each move.
E2  Train M-A0 (K=8, T=64, d=32, same architecture), M-1L, M-MLP (attn+MLP), d ∈ {8,16,32} sweeps.
E3  Export each selected checkpoint's float32 weights as exact dyadics: (Int mantissa, Nat exponent).
    Emit weights/<model>.json and a SHA-256; generate Lean data files that pack tables into large Nat
    literals (no Array/List literals with >256 entries). Round-trip test: Python exact-rational
    forward pass on the exported weights == float32 forward pass within 1e-5 on 10^4 contexts.
E4  Read-off: compute (β, p(i,j), σ, D, V) with the pre-registered formulas; store as exact rationals.
E5  Empirical ε: max |net − M|_∞ over (i) 10^6 random A0 contexts, (ii) adversarial search
    (hill-climbing + beam over token sequences), (iii) structured extremes (constant, alternating,
    N=0). ε_target := 2 × adversarial max. Record per regime N_c(x_i) ∈ {0,1,≥2}.
E6  Departure: compute w_M(N), S(M), and the H1/H2/H3 decomposition analytically; compare with
    network w(N), S. Success criterion: M reproduces ≥80% of the network's Hellinger departure from
    Bayes. If <80%, record the pre-registered negative outcome and continue (Tier 1 Lean still runs;
    the paper reports that the departure lives in the residual).
E7  Python twin of the Lean certificate checker (same algorithm, exact integers). It must accept
    the certificate and report table sizes, bit-lengths and a predicted kernel time per chunk.

PHASE L — LEAN (each item: frozen statement draft first, then proof; one task per commit)
Frozen statement drafts go in Statements/Explain/*.lean and are Comparator-registered before proving.
L1  Net.spec: exact semantics over ℚ skeleton + ℝ attention (Real.exp); lemma logits_real_eq.
L2  ExpInterval: dyadic exp enclosures with soundness from Real.exp_bound', Real.add_one_le_exp and
    argument reduction exp(x)=exp(x/2^k)^(2^k). Theorem ExpInterval.sound.
L3  softmax_logratio_le (+ KL ≤ 2ε, TV ≤ e^{2ε}−1 corollaries); attn_mass_bound (margin ⇒ leaked
    mass ≤ count·e^{−g}); group version for match/non-match position sets.
L4  Cert format + checkCert (structural recursion over packed Nats, no well-founded recursion, no
    Finset in the evaluated path) + Cert.check_sound.
L5  MS.explained: ∀ c i, ‖logits θ_MS c i − mech (readoff θ_MS) c i‖_∞ ≤ eps_MS c i,
    proved by Cert.check_sound + decide +kernel on chunked certificates (one theorem per chunk).
L6  MS.eps_small: ∀ c i, eps_MS c i ≤ ε_target.
L7  mech.weight_closed_form: exact w_M(N) with H1/H2/H3 decomposition.
L8  MS.underweights: ∀ N ∈ [5,T], w_M(N) ∈ [lo N, hi N] with hi N < N/(N+α).
L9  MS.net_underweights: network effective weight in [lo N − η, hi N + η], η explicit from ε.
--- Tier 1 ends here ---
L10 class_lower_bound: explicit δ(α,K)>0 such that no softmax(A(s)+γ·v) (v any attention-weighted
    one-hot average) matches p* within δ in max-log-ratio on two explicit contexts.
L11 A0.explained, A0.eps_small, A0.underweights, A0.net_underweights (M-A0).
L12 Hellinger_transfer: interval for S(net) from S(M) and ε; compare with measured S=0.0047.
L13 proof_length_curve: ≥3 certificate granularities for M-S with checked ε and kernel time.
--- Tier 2 ends here ---
L14 readout_class_optimal (reuse unique-minimiser + iterate-certificate theorems).
L15 MLP.explained / MLP departure theorem. L16 1L.cannot.
--- Tier 3 ---

PHASE W — PAPER
W1  paper/: main-track draft. Sections: thesis; model; mechanism; Lean theorem statements verbatim
    from frozen files; ε table (proved vs empirical); departure decomposition; representability
    bound; ablations; proof-length curve; related work (Gross et al.; Wu et al.; Yip et al.;
    Nanda/Zhong; Edelman et al.; Nichani et al.; Chen et al.; Ekbote et al.; Feder & Urbanke;
    Wurgaft et al.; TorchLean; Somani; crosscoder compact proofs); trust boundary section
    (real arithmetic vs float32 execution stated explicitly); retired-thesis appendix.
W2  Reproducibility bundle: weights hashes, certificates, `lake build` log, `#print axioms` output,
    Comparator + nanoda acceptance logs, kernel timings.

TASK DAG
T0.1 → T0.2 → E1 → E3(M-S) → E4 → E5 → E7 → L5
L1 → L2 → L3 → L4 → L5 → L6 ; L1 → L7 → L8 → L9 (L9 also needs L5)
E6 needs E4 ; W1 needs L9 and E6 (Tier 1 paper) ; E2 → L11 ; L10 independent after L3 ;
L12 needs L11 ; L13 needs L5 ; L14 needs L8 ; L15/L16 need E2.

ACCEPTANCE CRITERIA (a task is DONE only if all hold)
- Lean: `lake build` clean; no forbidden tokens in any file a frozen theorem depends on (gate script
  greps for sorry, admit, axiom, native_decide, ofReduceBool, ofReduceNat, implemented_by, extern,
  unsafe, trustCompiler); `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}; Comparator
  accepts against the frozen statement with both the Lean kernel and nanoda.
- Frozen statements reference weights by hash; any change to weights = new statement + amendment.
- Empirical: script, seed list, config and output hash committed; numbers in the paper regenerate
  from one command.
- Tier 1 complete = L1–L9 DONE on M-S and E1–E7 DONE.

DECISION RULES (instead of asking)
- If two options are equally justified, pick the one with the smaller trusted base, then the one
  with the shorter proof, then the one listed first here.
- Never fit mechanism parameters to network outputs. If a read-off formula is wrong, amend it in
  AMENDMENTS.md with evidence, re-freeze, and re-run E5.
- Never weaken a frozen statement silently. Weakening (larger ε, smaller N-range) is an amendment
  with reason, old/new text, and the empirical number that forced it.
- Prefer in-repo minimal numerics over external libraries; vendor an external library only if it
  builds on the repo toolchain and passes every gate.
- Kernel budget: if a single chunk exceeds the per-chunk time ceiling in the bundle config, split
  the chunk; never switch to native_decide.

ESCALATION LADDER (for any task that fails; climb in order, log each rung)
R1 Refine the certificate: tighter interval precision, better argument reduction, case split by
   N_c(x_i) ∈ {0,1,≥2} or by attention regime.
R2 Refine M by adding a pre-registered extra read-off term (e.g., token-dependent positional bias)
   — this is an amendment, not a fit.
R3 Change proof strategy granularity (brute-force tables for layer 1; factorized for layer 2).
R4 Shrink the target along the pre-declared grid (d_model, then T, then K), floor K=4, T=16, d=8.
   Re-run E1–E7 for the new target.
R5 Mark BLOCKED with: the exact failing goal, the measured gap (proved ε vs ε_target), kernel
   timings, and what would unblock it. A BLOCKED Tier 1 task requires R1–R4 all attempted.

CHECKPOINTS
After each DONE task: update STATUS.md (task, commit, gates, timings), commit, and write a bundle
checkpoint (frozen statements hash, weights hashes, certificate hashes, axioms output).

STOP CONDITIONS
Stop only when every task in the DAG is DONE or BLOCKED after R1–R5. Tier 3 tasks may be BLOCKED
after R1–R3. At stop, write FINAL_REPORT.md: what is proved (verbatim statements), proved ε vs
empirical ε, departure explained (yes/no with the percentage), every amendment, every BLOCKED item
with its unblock condition, and the paper path.
```