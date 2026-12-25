# Pre-registration addendum A9: Tier 1′ (context-dependent ε)
Committed before any Tier 1′ number is computed. Disclosure: before writing this file, I reasoned informally from *existing* results
(E6: S(net,Bayes) = 0.0069 and S(net,M) = 0.00077 on seed 0) that criterion 2 below is demanding. No new quantity was computed.

## Statement
For the A0 seed-0 checkpoint θ₀, every context c ∈ [8]^63 and every position i ∈ [0, 62]:
  ‖ net θ₀ c i − mech (readoff θ₀) c i ‖_∞ ≤ epsHat(φ(c, i))
- `net` is the exact real forward pass of `attn_only.Transformer` (pre-LN, both layers, final LN, unembedding) on input c.
- `mech` is `mech_ln.mech_logits(scores="readoff")` (A4 read-off).
- The norm is the raw (uncentred) ℓ∞ over the 8 logits.
- `epsHat` is a finite table over φ-cells.

## φ(c, i)
1. Count regime of N_c(x_i) = #{1 ≤ j ≤ i : x_{j−1} = x_i} (as `mech_ln.regime`, uncapped): {0, 1, 2–4, 5–9, ≥10}.
2. Position class: clean / late from A5 (seed 0: late = {57, 59, 60, 61, 62}, exactly the list in `results/explain/e5-a0-s0.json`).
3. Leak bucket of Lmax(c, i) = max_{1≤j≤i} λ(c_{j−1}, c_j, j), with λ the A8 table (`a8-cert.json`; Lmax = 0 for i = 0):
   {≤0.05, ≤0.1, ≤0.2, ≤0.5, >0.5}.
4. Variant φ′: as φ, but Lmax is taken over matched positions only (x_{j−1} = x_i). Unmatched keys are then constrained only by λ ≤ 1.

## epsHat and soundness
epsHat(cell) = max over query tuples (x_{i−1}, x_i, i) compatible with the cell of B(tuple; cell). B must be a sound bound valid for **every**
context in the cell with that query tuple, using λ ≤ the bucket's upper end for every constrained key (and λ ≤ its table value).
Two sound methods are allowed, both implemented in `fiveax/explain/eps_cell.py` and committed before the evaluation run:
- **N (norm chain):** Euclidean bounds through LN2, attention (score oscillation → ℓ1 attention difference ≤ e^{osc} − 1, capped at 2), the
  value mix, the final LN (`ln0_perturb`) and the unembedding column norms.
- **B (interval boxes):** the same chain, but the final LN and unembedding are propagated with componentwise dyadic boxes.
- Each method's bound is also capped by the trivial bound (max |net logit| + max |mech logit|, from boxes).

Arithmetic: exact integers (dyadic intervals at precision 2^-20 with outward rounding; integer square roots for norms, rounded outward).
Soundness check (mandatory): epsHat(φ(c, i)) ≥ the actual error on every evaluated pair. A violation is a bug: stop and fix before any decision.

## GO / NO-GO (seed 0)
- **Data:** 10^5 documents from the A0 training universe, stream 6 (calibration condition, not held out); all positions 0–62. Clean pairs are
  positions in the clean class.
- **Selection:** among (method ∈ {N, B}) × (variant ∈ {φ, φ′}), the pair with the largest criterion-1 coverage is selected (ties: N, then φ).
- **Criterion 1:** the fraction of clean pairs with epsHat(φ(c, i)) ≤ 0.5 is ≥ 0.70.
- **Criterion 2** (all pairs):
  - S(net) = hS(Bayes, net) and S(M) = hS(Bayes, M), with Bayes the Dirichlet posterior mean of the A0 universe.
  - Δ = sqrt(mean over pairs of (e^{epsHat} − 1)² / 2). By the averaged transfer, √S(net) ∈ [√S(M) − Δ, √S(M) + Δ].
  - Band = [max(0, √S(M) − Δ)², (√S(M) + Δ)²]. The criterion requires band width < S(net).
- **GO** iff both criteria hold for the selected pair. Otherwise **NO-GO**: record FINDING X8 with the numbers, build no Lean table, keep the
  generic theorems.
- **Reported in either case:** coverage at 0.25 / 0.5 / 1.0 for all four pairs, Δ, the band, S(net), S(M), and the distribution of
  epsHat − actual error.
- **If GO:** a kernel-checked table for seed 0, then coverage on seeds 1–4 via the twin (their own λ tables and A5 late lists).

## Lean (in either case)
- Pointwise transfer: `hell_ctx_le` (already proved): h(net_c, M_c) ≤ (e^{ε_c} − 1)/√2.
- **Averaged transfer** (new): |√S(P*, net) − √S(P*, M)| ≤ sqrt(mean_c (e^{ε_c} − 1)² / 2) for pointwise ε_c.
- **Generic soundness** (new): the norm-chain composition behind method N, for abstract vectors, attention weights and LN, stated
  before proof in `lean/WIP/Explain.lean`.
