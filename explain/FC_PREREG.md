# FC0: Pre-registration of Phase FC (input-conditional output-level certification)

Plan: `explain/FC_PLAN.md` (v2; v1 kept verbatim as `FC_PLAN_v1.md`; the author's agent prompt is `FC_PROMPT.md`).
- Written before any FC computation: no FC1+ number exists when this file is committed.
- The DECISION seeds below are derived from this file's commit hash.
- Any later change is an amendment in `explain/AMENDMENTS.md` and says what had been seen first.
- Lean bindings live in `lean/FiveAxioms/FCDefs.lean` (definitions only).

## 1. Objects (bound to existing repo definitions)
- **Models.** The A0 checkpoints `explain/checkpoints/a0-s{0..4}/final.pt`, with sha256 as in `explain/HASHES`:
  - attention-only, 2 layers, d = 64, K = 8 tokens, T = 63 positions, 38,272 parameters, pre-LN with eps 1e-5.
  - Design seeds: 0 and 1. Confirmation seeds: 2, 3 and 4, each run once with the procedure frozen.
- **net** is the network's logits:
  - Python: `analysis/x_l2_common.fwd(C, x)["logits"]`.
  - Lean: `X.L3W.netLogits` (`FCDefs.lean`, extending `X.L2W` from `L2BDefs.lean` and `X.L1W` from A8).
- **M** is the A4 read-off mechanism:
  - Python: `x_l2_common.mparts(C, x)["logits"]` = `mech_ln.mech_logits(..., "readoff")`.
  - Lean: `X.L3W.mechLogits`.
  - Layer-1 residual: the read-off `R1`. Layer-2 scores: `(q_tok[x_i] + q_pos[i]) · K2[x_{i−1}, x_i, i]`. Values: `Vt = LN2(R1) Wv2 Wo2`. Final LN and unembedding are exact.
- **Error metric:** the centred ℓ∞ logit gap, `err(c,i) = max_y |cgap(net, M)_y|`.
  - Python: `fiveax.explain.mech.eps`. Lean: `X.cgap`.
  - This is the metric of X4–X9. The plan's "‖·‖∞" is read as this centred form. Softmax-invariant shifts are not errors.
- **Clean pair:** `(c, i)` with `1 ≤ i ≤ I*` and `i ∉ late(seed)`, where late is the `late_positions` of `results/explain/e5-a0-s{seed}.json`:
  - s0: 57–62; s1: 62; s2: 55–62; s3, s4: 61–62.
  - This is the X9 clean predicate restricted to the certified position range.
- **Certified position range `I*`:**
  - `I* = 30` (`FrozenX.a0_l2b_30`).
  - `I* = 56` if `a0_l2b_56` (CX3) is CI-checked before DECISION look 1 is drawn.
  - The value used is written into the decision ledger before the draw and never changed afterwards.
  - The diagnostics stages (FC1, FC2, FC4) report both ranges.

## 2. Statements (frozen shapes; `E` is the FC-DEF-E bound frozen at FC3)
- **FC-T1:** `X.FCStmt θ_s E_s I*`, i.e. `∀ c i, 1 ≤ i ≤ I* → ∀ y, |cgap(net, M)_y| ≤ E_s(c,i)`.
  - Proved as one generic symbolic soundness theorem plus kernel-certified tables for seed `s`.
- **FC-T3a:** `X.FCMarginStmt θ_s E_s I*`. M's strict argmax with margin > 2E implies the same strict argmax for the network.
- **FC-T3b, T3c, T3d:** underweighting vs Bayes, TV ≤ E/2, KL ≤ 2E, Hellinger.
  - Stated in FC8 by instantiating the Comparator-accepted transfer lemmas (`softmax_logratio_le`, `kl_le_of_logit_close`, `l1_le_of_logit_close`, `hellinger_transfer`) at ε = E_s(c,i).
  - No other form is allowed.
- **FC-T4:** `E_s(c,i) ≤ g(ψ(c,i))`, with g explicit and monotone. ψ = (N_c(x_i), max/Σ λ over matched keys, position class, σ_LN2, σ_LNf).
- **FC-T2 (statistical):** P_{A0}[E_s ≤ 0.5 | clean pair] > 0.80, via an exact one-sided Clopper–Pearson lower bound (§5).
- **FC-T5:** FC-T1 with M replaced by the rung's mechanism (§4).
- **FC-T6:** exact δ by urn branch-and-bound. Appendix only, never headlined.

## 3. The E DSL and complexity cap (frozen)
- **What E(c, i) may read:**
  - M's own exact intermediate quantities at (c, i): `aM` row, `hM_i`, `σ_f(hM_i)`, and M's logits. These are the explanation's prediction; their cost is counted in DL(M), not DL(E).
  - The tokens and positions of c.
  - Evaluation tables: rational entries keyed by atom `(x_{j−1}, x_j, j)` (4,032 keys), query key `(x_i, i)`, token, token pair or position.
  - Rank-r factor tables (r ≤ 16) for pair terms.
- **Operations:** + − × ÷ min max |·|, certified rational enclosures of exp/log/√, sorting ≤ T keys, and dot products of length ≤ 16.
- **No length-d (64) operation of E's own.**
- **Ops cap:** E's own work ≤ 64·T² = 254,016 scalar operations per (c, i) pair. A length-r dot product counts as r.
- **Table cap:** total evaluation-table entries ≤ 258,048 = 4,032 × 64, the size of *one* of M's own tables (`R1`; M uses three: `R1`, `K2`, `Vt`).
- **Deviation from plan v2 (made here, before any FC computation).**
  - The plan's cap of 0.25 × parameters = 9,568 entries is below the A8 λ table (4,032) plus a single further per-atom scalar table (4,032).
  - So the plan's own R0 design (λ, LN σ and value tables, all keyed by atom) cannot satisfy it.
  - The frozen cap ties E's size to M's: E may store less than one residual vector per atom.
  - The headline must report DL(E), DL(M) and DL(weights) side by side. No claim that E is smaller than the network is made unless it is.
- **DL(E)** = bits of evaluation tables + bits of the evaluator source in `fiveax/fc/dsl.py`. Rationals are counted at their stored numerator and denominator bit lengths.
- **Certificate witness data** (hints the kernel re-checks) is not part of E and is reported separately.

## 4. Ladder (pre-declared order; a rung runs only if the previous one misses)
- **R0:** M with basic E, using closed-form attention intervals (FC_PLAN §3.3a) and the margin lemma (§3.3b).
- **R1:** M with tightened E:
  - Vertex-Softmax directional optimum (§3.3c);
  - token-coupled Dinkelbach minima (§3.3d);
  - query-shared difference intervals `s_j − s_k`, which cancel the common query term (the row-common-mode lever, `docs/FC_FEASIBILITY.md` §4).
- **R2:** leaky mechanisms, first that passes. All are read off from weights and none is fitted to outputs:
  - **M′₁:** M with the read-off layer-1 residual `R1` replaced by the network's exact layer-1 residual `h1`. Layer 1 is fully certified by A8, so its error is moved into the mechanism. Layer-2 read-off is unchanged, applied to `LN2(h1)`.
  - **M′₂:** M′₁ plus the structural layer-2 query term: the score adds `E_str,r(query atom) · K2(key)`. Here `E_str = Q2(a,b,i) − (q_tok[b] + q_pos[i])` is truncated to its top r ≤ 16 singular directions, computed by SVD of the weight-derived table. L2B_DESIGN found the singular values fall after 14.
  - **M′₃:** M′₁ with the full atom-keyed query `Q2(x_{i−1}, x_i, i)` replacing `q_tok + q_pos`.
    - *Deviation from plan v2:* its M′₃ (soft partial match weighted by overlap plus a sink pseudo-count) has no fit-free definition for this 8-token Markov model.
    - This rung is the nearest read-off analogue: it removes the read-off compression of the query entirely.
- **R3:** a descriptive coverage curve at ε = 0.75. No GO language.
- **How rungs count toward the caps:** a rung's mechanism tables count toward DL(M′), not DL(E). The §3 caps apply to E at every rung.

## 5. Streams, looks and statistics
- **DIAGNOSTICS:** stream 8 (documents 0 … 99,999; X9 used 0 … 9,999). Use is unlimited.
- **Holdout:** stream 9 (documents 0 … 9,999), used through Thresholdout (threshold 0.02, noise σ 0.01, budget 50 queries) for any quantitative choice tuned on diagnostics. Every query is logged in `results/fc_thresholdout.jsonl`.
- **DECISION look k (k = 1, 2, 3).**
  - `h_k = SHA-256("<FC0 commit sha>" + "FC-look" + str(k))` as lowercase hex; stream id `1_000_000 + int(h_k[:8], 16)`.
  - Documents 0 … 9,999. One clean position per document, drawn uniformly from that seed's clean set with `numpy.random.default_rng(int(h_k[8:24], 16) + seed)`.
  - This gives 10,000 independent clean pairs per seed.
  - A look is consumed as soon as any sample is drawn. Each draw is appended to `results/decision_ledger.jsonl` (look, seed, I*, n, sha256 of the sample) before any E is evaluated on it.
- **Levels:** α₁ = 0.01, α₂ = 0.015, α₃ = 0.025 (total 0.05).
- **GO at look k:** the exact one-sided Clopper–Pearson lower bound on P[E ≤ 0.5] is > 0.80 at level α_k on **both** seed 0 and seed 1.
  - On GO, seeds 2–4 are run in the same look at the same α_k. B4 if ≥ 2 of them fail.
- **Ceiling (FC1):** ceiling(r) = P_diag[err_r ≤ 0.5] on clean pairs.
  - GO to FC2 iff ceiling ≥ 0.85 for some rung.
  - The in-cell adversarial sup uses the D1–D6 hill-climb harness.
- **FC2 gate:**
  - 0 violations of `err ≤ E` on ≥ 10⁶ diagnostic clean pairs per design seed (any violation is a bug: stop and fix);
  - float and outward-rounded rational E agree within 1e-9 relative;
  - GO to Lean iff diagnostic coverage P[E ≤ 0.5] ≥ 0.85.
- **Kernel audit (FC7):** 64 contexts per seed, picked by `h_1`, all positions 1 … I*. Lean-evaluated E equals twin E exactly as rationals.
- **i₀ for exact masses (FC-T6):** the largest i whose Pólya-urn prefix enumeration takes ≤ 2 CPU-h in the twin.

## 6. Compute and trust
- **Labels:** "CI-checked" (GitHub runners, untrusted oleans), "gold-checked (Lean)", "gold-checked (two-kernel)" (clean rebuild on one machine plus `lake comparator` with Lean and nanoda).
  - "Kernel-checked" in the paper means gold-checked.
  - Builds in this container are labelled "agent-checked (Lean)". They are a single-machine build but not a clean, independent one.
- **Privacy constraint from the author (2026-12-24):** "Keep everything local/private until I say otherwise."
  - The agent never pushes.
  - Every external-compute step (GitHub shards, GCP/Azure VMs) is an entry in `state/HUMAN_ACTIONS.md`. Until the author acts, the work runs in this container.
- **Kernel caps (B3):** per theorem ≤ 15 GB peak and ≤ 2 CPU-h after chunking ×4. Each leaf is capped under the 13.7 GB container cgroup when run here.
- **Nanoda:** an instance is labelled single-kernel if nanoda takes > 10× the Lean kernel's time or OOMs at 60 GB. Generic theorems must pass both kernels.
- **L2-B N = 56 (CX3):** authorised by the author through the pasted FC prompt (AMENDMENTS FC-A1). Total external kernel compute ≤ 150 CPU-h.

## 7. BLOCKED states (headlines pre-written in FC_PLAN §11)
- **B1:** ceiling < 0.85 on all rungs.
- **B2:** 3 failed proof architectures, or > 150 proof commits on fc_sound.
- **B3:** kernel resource cap exceeded after chunking ×4.
- **B4:** ≥ 2 of seeds 2–4 fail confirmation.
- **B5:** 3 looks spent without GO.

## 8. Commit rule for this phase
Messages read `FC<k>|CX<k>: <what> [stream=DIAG|DEC|NONE] [gates: …]`. This joins FC_PROMPT rule 6 with the CLAUDE.md commit format.
