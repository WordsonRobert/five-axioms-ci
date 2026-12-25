# PREREG_L2: layer-2 induction head (subcircuit B) and output path (subcircuit C) of A0 — pre-registration (A10)

Committed before any L2 computation. Its sha256 goes into `explain/HASHES` in the same commit.

**Source.** Author decision A10 (`explain/AMENDMENTS.md`) adopts the uploaded plan "Finishing the A0 Circuit …". Its targets are renamed to
avoid colliding with our existing amendment A9:
- the upload's A9 (layer-2 scores) becomes **L2-B**;
- its A10 (logits conditional on L2-B) becomes **L2-C**;
- its A11 (probability-weighted faithfulness) becomes **L2-W**.

The rules are unchanged: M is read off, never fitted; `decide +kernel` only; amendments are logged; one task per commit; the exact-integer
twin comes before any Lean table; held-out conditions are never touched; prereg-v1 stays untagged.

**Disclosure of prior knowledge.** Before writing this, the analyst knew two results.
- X8 (A9 Tier 1′). The norm chain is vacuous at LN2. With the A9 cells (count regime, position class, worst leak so far), 83% of clean
  pairs lie in cells whose observed maximum error exceeds 0.5.
- The E5/X7 adversarial maxima.

The L2 cell definition below differs from the A9 one: it uses matched-key leaks, the query's own leak, and LN2 σ. It was nevertheless chosen
with X8 in view.

**Corrections to the uploaded plan.**
- **The read-off is not linear.** The A4 mechanism M already applies the final LayerNorm: `mech_logits` returns `LN_f(R1_i + Σ_j a_ij Vt_j) U`.
  So D3(iii) as written (M → M_LN) is the identity. It is replaced by the test given under D3.
- **No Comparator registration yet.** Comparator registration of new statements needs the pending protected-file amendment (X-REG in
  `state/DECISIONS.md`); only a human can apply it. Until then, every L2 statement is declared in `lean/WIP/*.lean` before proof and checked
  verbatim by a generated check file (the `tools/check_explain.py` pattern). `#print axioms` must report a subset of {propext, Classical.choice,
  Quot.sound}. Comparator is BLOCKED(amendment) and is not claimed.
- **No second kernel.** No second-kernel checker is installed (lean4checker, nanoda). If one can be installed locally, it is run; otherwise
  "two-kernel" is reported as not done.

## Fixed data and objects
- **Models.** A0 seeds 0–4 (`explain/checkpoints/a0-s{k}/final.pt`, hashes in `explain/HASHES`). Seed 0 is the formal target.
- **Mechanism.** M = `mech_ln.mech_logits(scores="readoff")`. The read-off score is S_M(c, i, j) = (q_tok[x_i] + q_pos[i])·K2[x_{prev j}, x_j, j].
- **Position classes.** Per seed, from `results/explain/e5-a0-s{k}.json` `late_positions` (seed 0: 57–62). Clean = not late.
- **Leak table.** λ from A8 (`a8-cert*.json`), rounded up when read from JSON.
- **Error.** err(c, i) = centred ℓ∞ logit difference (`mech.eps`), as in E5/X7.
- **Random sets.**
  - Diagnostics: 10⁴ documents from stream 8, all 63 positions.
  - GO/NO-GO and coverage: 10⁵ documents from stream 7.
  - Neither stream has been used before.
- **Adversarial set (per seed).** Hill climbing exactly as in E5 (200 restarts, 50 single-token proposals per restart, 40 rounds,
  rng seed 11). The objective is the maximum of err over clean positions. Restarts are random (rng seed 11) plus the E5 worst contexts.
  The adversarial set is the top 100 distinct final contexts, each paired with its argmax clean position.

## Hypotheses (each labelled with a falsifying measurement)
| id | hypothesis | expected type | measurement and decision |
|---|---|---|---|
| H-A1 | Leaky layer-1 rows at **matched** keys drive adversarial error | real | D1: fraction of adversarial pairs whose max λ over matched keys j ≤ i is > 0.2. REAL if ≥ 0.70 and ≥ 2× the random-set fraction. D3(ii) also counts as support if the clamp removes ≥ 50% of adversarial error |
| H-A2 | LN2 small variance amplifies perturbations | looseness | D5: median ratio of norm-chain to linear-fractional score-change bound over key atoms. LOOSENESS if ≥ 3. D6: REAL if freezing the LN2 scale cuts the mean adversarial error by ≥ 50% while changing the random-set mean error by ≤ 20% |
| H-A3 | Final-LN nonlinearity is the residual failure (reformulated; M already contains LN_f) | real | D2: Shapley share of the final-LN-scale term in the adversarial error. REAL if ≥ 0.5 |
| H-A4 | Token × position score cross terms (layer-2 score read-off error) | real | D3(i): replacing the network's layer-2 attention by M's attention (network values kept) removes ≥ 50% of the mean adversarial error ⇒ the score/attention error dominates. D2 attention-term share ≥ 0.5 is supporting |
| H-A5 | Sink competition (position-0 key) | real | D1: REAL if ≥ 70% of adversarial pairs have network sink mass a_{i,0} > 0.5 **and** regime N ≤ 1 |
| H-A6 | Leak spread across many keys | looseness | Twin (Phase 2): the atom-coupled bound against the X8 norm-chain bound on the same cells. Reported, not a decision |

## Diagnostics (all 5 seeds; one commit each)
- **D1 Adversarial anatomy.** For each adversarial pair (c, i), and for the random set summarised for comparison, record:
  - i and the regime N_c(x_i);
  - the number of distinct followers among matches;
  - the λ of every matched key, and of the triple at i;
  - the LN2 σ at matched keys and at i, and LN_f σ at i;
  - the network sink mass, and the top-5 non-matched keys by network layer-2 attention.

  Clustering rule: each binary feature in the fixed list below is tested. Any feature true for > 70% of the top-100 pairs, and with a lift of
  at least 2× over the random set, is added to φ as a further binary cell split. The fixed list:
  - (f1) max matched λ > 0.2;
  - (f2) query λ > 0.2;
  - (f3) min matched-key LN2 σ < 0.5;
  - (f4) sink mass > 0.5;
  - (f5) distinct followers ≥ 3;
  - (f6) N ≤ 1;
  - (f7) i ≥ 50;
  - (f8) LN_f σ at i below the random-set 5th percentile.
- **D2 Path expansion.** Three swaps take M to the network:
  - h1: layer-1 residual atoms R1 → actual network layer-1 residual;
  - V: values computed from atoms → values computed from the actual residual;
  - A: M's layer-2 attention → the network's layer-2 attention.

  The final LN is applied at the end of every path. Report the Shapley value of each swap (mean over the 6 orderings) of the centred ℓ∞
  error, on the random and adversarial sets. The H-A3 term is separate: the network logits minus the network's own pre-LN residual read
  through LN_f with σ frozen at M's σ.
- **D3 Swap tests.**
  - (i) The network with its layer-2 attention replaced by M's attention.
  - (ii) The network with layer-1 attention clamped to the exact previous-token one-hot (position 0 attends to 0).
  - (iii) Replacing the plan's M_LN: M with a linear readout, i.e. LN_f linearised at M's own σ, so that only the attention-mixture
    direction changes. Reported only; M is **not** amended by D3 under this prereg.

  The error against M is reported on both sets.
- **D4 LN variance.** Histograms of LN2 σ (keys, queries) and of LN_f σ on the random and adversarial sets. List the atoms (a, b, j) whose
  exact atom σ is < 0.5.
- **D5 Projection against norm.** For each key atom, the A8 leak polytope is P(a′, b, j) = λ·conv{0, v1(t, k) − v1(a′, j−1) : t ∈ [8],
  k ≤ j, k ≠ j−1}. Compute the bound on the score change |Δ⟨q, Wk LN2(κ + r)⟩| for the read-off query of each query token two ways:
  - (a) the norm chain (`ln0_perturb`);
  - (b) linear-fractional: the numerator is maximised at polytope vertices, and the denominator is bounded below by
    ‖Pκ‖ − max‖Pr‖ (sound).

  Report the ratio (a)/(b), using float arithmetic for this diagnostic only.
- **D6 LN-scale freeze (sanity only).** Replace the LN2 1/σ by its per-position mean over the random set, then the LN_f 1/σ likewise, and
  report the change in random and adversarial error. The optional LN-free fine-tune is **not** run: it would be a new training run on A0
  data and is not needed for any decision.

## Cells φ for L2
φ(c, i) consists of:
- regime bucket N_c(x_i) ∈ {0, 1, 2–4, 5–9, ≥10};
- position class;
- matched-λ bucket of max_{j ≤ i, x_{j−1} = x_i, j ≥ 1} λ(x_{j−1}, x_j, j) ∈ {≤0.05, ≤0.1, ≤0.2, ≤0.5, >0.5}, with value 0 if there is no match;
- query-λ bucket λ(x_{i−1}, x_i, i) on the same buckets (0 at i = 0);
- matched-key LN2-σ bucket: the minimum exact atom σ over matched keys, in {<0.5, 0.5–1, ≥1, none};
- any D1-selected binary features.

## L2-B (score theorem): target and design freeze
**Target.** For all c, every clean i, and j ≤ i:
|score2_net(c, i, j) − S_M(c, i, j)| ≤ Δ(index).

Before any twin evaluation run, a design memo (`explain/L2B_DESIGN.md`) is committed. It fixes:
- the index set of Δ, chosen from the cost pilot;
- the bounding method, in this order of preference: exact atoms; linear-fractional LN2 over the leak polytope; query leak by
  `ln0_perturb`; optional low rank Wq Wkᵀ = U Vᵀ + E.

**Abort rule.** If the single-query-position kernel pilot extrapolates to > 30 CPU-hours, redesign; at most 2 redesigns, then
BLOCKED(cost).

**Soundness check (mandatory).** The twin Δ must be ≥ the true score error on every pair of the random and adversarial sets (10⁵ × 63 × 64
pairs at most; subsampled to 10⁴ documents if the memory limit requires it). Any violation means STOP and fix.

**Reported.** The fraction of clean (context, i, j) pairs with Δ ≤ 0.5, ≤ 1, ≤ 2, and a corollary matched-mass table μ(φ). L2-B has no
GO/NO-GO; its only gates are the cost abort and soundness.

## L2-C (logits conditional on L2-B): GO/NO-GO, decided in the twin before any Lean table
ε̂(φ-cell) is the twin's sound bound for err in the cell, using:
- L2-B's score intervals;
- Vertex-Softmax / Dinkelbach sign certificates for attention-weighted value sums with per-position token coupling;
- final LN as a linear-fractional map, with the denominator bounded at polytope vertices or by a sound lower bound.

**GO iff both hold** on the 10⁵ stream-7 documents (clean pairs):
- (1) the cells with ε̂ ≤ 0.5 together hold ≥ 80% of clean pairs;
- (2) in every such cell, ε̂ ≤ 3 × the empirical worst case in that cell. The worst case is the maximum over sampled pairs and over
  adversarial pairs falling in the cell.

**Mandatory soundness check.** ε̂ ≥ err on every sampled and adversarial pair.

**NO-GO.** Record a finding with the numbers, keep L2-B, and skip the L2-C Lean table. If GO: a kernel pilot on one position, then the full
table on seed 0, with coverage on seeds 1–4 by the twin.

## L2-W (probability-weighted faithfulness)
A twin-only feasibility study: prefix-cylinder branch-and-bound under the Pólya-urn form of the A0 law, with exact rationals for α and Q.
Report a sound δ for at most 2 choices of φ. Formalise only if δ ≤ 0.1 **and** L2-C is GO.

## Escalation ladder
1. Refine φ (only with features from the D1 list, declared before the next twin run).
2. Refine atoms: add x_{j−2}, or position bands.
3. Tighten LN by full vertex enumeration of the leak polytope.
4. Shrink the claim to L2-B only.
5. Report BLOCKED with the failing atoms and twin evidence.

Every escalation step is committed before the run it affects.

## Outputs
- `results/explain/l2-d{1..6}-s{k}.json`
- `results/explain/l2b-*.json`, `results/explain/l2c-*.json`, `results/explain/l2w-*.json`
- per-φ error-budget table in `explain/FINAL_REPORT.md`
- paper section "Subcircuits A/B/C"

## Addendum A10.1 (author, recorded before the computations it governs; D1–D3 seed-0/1 results were known when it was written)
1. **Cells.** φ is built around the A8 λ buckets of **matched** keys; the matched-λ component above already does this. Every per-cell error
   budget (L2-B and L2-C) is also reported separately for two strata:
   - (S-clean) every matched key j ≤ i has λ ≤ 0.2;
   - (S-broken) some matched key has λ > 0.2.

   The 0.2 threshold is the D1 feature f1.
2. **LN-denominator bound.** The Cauchy–Schwarz bound is s(x) = ‖(Px/√d, √eps)‖ ≥ ⟨Px, ζ⟩ for every ζ with d‖ζ‖² ≤ 1. It turns the
   linear-fractional score into an affine-over-affine form whose extremes over the leak polytope are at vertices. Both signs of the numerator
   are handled:
   - **upper bound** on N/s: if the maximum of N over the polytope is ≥ 0, use N/L with L = ⟨Px, ζ⟩ > 0; otherwise N is negative
     everywhere and N/s ≤ max N / s_up, where s_up is an upper bound on s (convex, so attained at a vertex, or bounded by the triangle
     inequality);
   - **lower bound:** symmetric, applying the same argument to −N.

   Before any Lean work, the twin is validated against brute force (exact network scores on every sampled context and every adversarial
   context of D1, and on contexts constructed to realise extreme leak vertices). Any violation means STOP and fix.
3. **Mass of the clean stratum.** After L2-B, the twin estimates the A0 probability mass of (context, clean position) pairs in S-clean.
   - Sampled on stream 7: reported for planning only.
   - Sound: via L2-W prefix-cylinder bounds, if L2-W is attempted.

   If the sampled mass is ≥ 0.8, L2-W is prioritised over L2-C's Lean table.
4. **Comparator.** X-REG awaits the human. Until it is applied, statements are only self-checked (statement-verbatim check plus
   `#print axioms`).
