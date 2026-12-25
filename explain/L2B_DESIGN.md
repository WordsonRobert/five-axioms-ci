# L2B_DESIGN: design freeze for the L2-B layer-2 score theorem (PREREG_L2 §L2-B)

This memo is committed before any twin evaluation run.

**Disclosure.** Three float prototypes informed the design. None is an evaluation; all ran on seed 0, on stream-8 contexts or on atoms only.
1. Exact optimisation of the key-side score change over the leak polytope, 40 atoms. Median 0.38 at median λ 0.09, against 2.4 for D5's
   decoupled linear-fractional bound.
2. The rank of the structural query error E_str = Q2(a,b,i) − qM(b,i). The singular values fall after 14 (2.0, 1.8, 1.8, 1.4, then 0.34).
   A rank-16 remainder gives |E_r·K2| ≤ 0.011.
3. A prototype of the full bound on 1500 random (context, i, j) pairs, with no violations:
   - **norm-product cross term:** median Δ 6.3 (the cross term dominated);
   - **with the exact Δn decomposition below:** median Δ 0.83–0.86; Δ ≤ 0.5 for 31%, ≤ 1 for 57%, ≤ 2 for 84%;
   - **true error:** median 0.093.

## Statement (seed 0; declared in `lean/WIP/L2B.lean` before proof)
For every context c ∈ [8]^63, every clean query position 1 ≤ i ≤ 56 and every key position 0 ≤ j ≤ i:

  |s_net(c, i, j) − S_M(c, i, j)| ≤ Δ̂[cell(c, i, j)].

The terms are:
- **Network score.** s_net = ⟨LN2(h1_i) Wq, LN2(h1_j) Wk⟩ / 8, the exact real layer-2 score. h1 is the exact layer-1 residual, as in
  `L1W.attn`, extended by one block.
- **Read-off score.** S_M = (q_tok[x_i] + q_pos[i])·K2[x_{prev j}, x_j, j].
- **Cell.** cell = (i, j, B(λ_i), B(λ_j), [x_{j−1} = x_i ∧ j ≥ 1]), where B buckets λ on {≤0.05, ≤0.1, ≤0.2, ≤0.5, ≤1}.
- **Table.** Δ̂ is a stored rational table with 56·58/2 · 5 · 5 · 2 ≈ 8·10⁴ entries.

Hypotheses: the A8 theorem for every position, which gives each position's layer-1 previous-token attention ≥ 1 − λ.

## Bound (both sign cases explicit)
Write x = κ + r for each position.
- **Atom.** κ(a, b, j) = h0(b, j) + v1(a, j−1), with a = x_{j−1}. At j = 0 the atom is exact: r = 0.
- **Leak.** r ∈ P = λ·conv{0, v1(t, k) − v1(a, j−1) : t ∈ [8], k ≤ j, k ≠ j−1}, by A8, since Σ_{k≠j−1} a_k ≤ λ.
- **Normalisation.** n(x) = Px/s(x), with s(x) = √(‖Px‖²/d + eps), and ℓ = γ⊙n + β. Let Ã = diag(γ) Wq Wkᵀ diag(γ)/8.

The error splits exactly as s_net − S_M = STR + K + Q + X:
- **STR**, structural: ℓ̄_i Wq Wkᵀ ℓ̄_jᵀ/8 − qM(b, i)·K2(a′, b′, j). It is an atom-pair quantity with no leak.
- **K**, key leak with the query at its atom: ⟨w_K, n(κ_j + r_j) − n̄_j⟩, with w_K = γ⊙(Wk Wqᵀ ℓ̄_i)/8.
- **Q**, query leak with the key at its atom: ⟨w_Q, n(κ_i + r_i) − n̄_i⟩, with w_Q = γ⊙(Wq Wkᵀ ℓ̄_j)/8.
- **X**, cross: (n_i − n̄_i) Ã (n_j − n̄_j)ᵀ.

**Directional terms K and Q.** Bound N(x)/s(x) − N(κ)/s(κ), with N(x) = ⟨w, Px⟩:
- **Denominator.** Cauchy–Schwarz gives s(x) ≥ L(x) = ⟨Px, ζ⟩ for ζ = Pκ/(d·s̄), since d‖ζ‖² ≤ 1. L is affine, so its minimum over P is
  attained at a vertex: L_lo = min_v L(κ + v). The bound needs L_lo > 0; otherwise the cell is trivial.
  The upper bound is s(x) ≤ s_up = √((‖Pκ‖ + max_v ‖Pv‖)²/d + eps). This is the triangle inequality plus the fact that the convex ‖P·‖
  is maximal at a vertex.
- **Upper bound of N/s.**
  - If N_max = max_v N(κ + v) ≥ 0, then N/s ≤ N_max/L_lo. This holds both where N ≥ 0 (since s ≥ L ≥ L_lo > 0) and where N < 0
    (then N/s < 0 ≤ the bound).
  - If N_max < 0, then N < 0 everywhere and N/s ≤ N_max/s_up.
- **Lower bound.** The same argument applied to −w.

**Cross term X.** Use the exact identity n(x) − n̄ = Pr/s(x) + Pκ·c(x), where c(x) = 1/s(x) − 1/s̄ ∈ [1/s_up − 1/s̄, 1/L_lo − 1/s̄]. Then
X = T1 + T2 + T3 + T4, with:
- T1 = (Pr_i Ã Pr_jᵀ)/(s_i s_j). The numerator is bilinear in the polytope weights, so its extremes lie at vertex pairs; it is multiplied
  by the interval 1/(s_i s_j) ∈ [1/(s_up,i s_up,j), 1/(L_lo,i L_lo,j)].
- T2 = c_j (Pr_i Ã Pκ_jᵀ)/s_i.
- T3 = c_i (Pκ_i Ã Pr_jᵀ)/s_j.
- T4 = c_i c_j (Pκ_i Ã Pκ_jᵀ).

All products are interval products with both signs handled.

**Decoupling, for kernel cost.** Maxima over vertices are taken separately for each factor: prefix maxima over k ≤ j of the shared tables,
and the decoupled form max(Σ) ≤ Σ max. The prototype lost 4% against per-vertex ratios.

## Exact arithmetic
- Weights are exact float32 rationals, as in A8.
- 1/s̄ and s_up use certified square-and-compare enclosures, as in A8 `invSqrt_enclose`.
- All tables are built from shared Gram blocks over the base vectors {h0(t, k), v1(t, k), β}, with 504 + 504 rows:
  - Ã-weighted blocks for STR, K, Q and X;
  - plain blocks for ζ and L.
- Integers are dyadic at scale 2^-P with outward rounding: P = 24 for weights and Gram entries, as in A8.

## Twin and soundness validation (mandatory, before any Lean work)
`fiveax/explain/l2b_twin.py` (exact integers) computes Δ for every atom pair, then the per-cell Δ̂. It is validated against exact float64
network scores:
- all (context, i ≤ 56, j ≤ i) pairs of 10⁴ stream-8 documents;
- the D1 adversarial contexts of seed 0;
- contexts built to realise extreme leak vertices, using a structured search that maximises |s_net − S_M| per cell by hill climbing,
  200 restarts, 40 rounds.

Any violation means STOP and fix.

## Cost pilot (abort rule from PREREG_L2)
A Lean pilot builds the Gram blocks for one query position (i = 30) and checks Δ̂ for that row. Extrapolated CPU time above 30 CPU-hours
means redesign. The first redesign drops the cross-term vertex-pair tables in favour of a ball bound. The second coarsens the index set:
query token only, taking the union over x_{i−1}.

## Addendum R (escalation after the cost pilot; committed before any run of the redesigned twin)
The pilot measured about 3.6k kernel multiply-adds per second (`results/explain/l2b-pilot.json`). The as-designed run extrapolates to about
109 CPU-hours, above the 30-hour abort. Redesign 1 alone leaves the per-pair 64-dimensional tables, so its cost stays of the same order.
Both pre-registered redesigns are therefore applied, plus one further refinement (R3) that replaces per-(atom, vertex) 64-dimensional
tables by Cauchy–Schwarz bounds. The statement form is unchanged:
Δ̂[i, j, B(λ_i), B(λ_j), matched]. With R2, the entries no longer depend on B(λ_i): the table is constant along that index, which is still
a sound table of the frozen form.
- **R1 (ball cross term).** |X| ≤ ρ_i · ‖Ã‖ · ρ_j. Here ρ is a per-atom upper bound on ‖Δn‖ = ‖Pr/s + Pκ·c‖ ≤ λ·max_v‖P d_v‖/L_lo +
  ‖Pκ‖·max(|c_lo|, |c_hi|), and ‖Ã‖ is a certified operator-norm bound, min(‖Ã‖_F, √(‖Ã‖₁‖Ã‖_∞)).
- **R2 (query token only).** A query "atom" is (b, i). Every query-side quantity (Qv − qM, wK, the base vertex, λ_i, L_lo, s_up, 1/s̄) is
  replaced by its outward hull over x_{i−1} = a ∈ [8]: intervals hulled, λ maximised, L_lo minimised, s_up maximised. Every per-a value lies
  in the hull and every later operation is interval-monotone, so the result is sound.
- **R3 (Cauchy–Schwarz vertex terms).**
  - The L_lo numerator uses min_v⟨P d_v, Pκ⟩ ≥ −max_v‖P d_v‖·‖Pκ‖, so the ⟨Pv, Pκ⟩ table is dropped.
  - The Q-term vertex variation uses |⟨wQ(k), P d_v⟩| ≤ ‖wQ(k)‖·max_v‖P d_v‖.
  - The K-term vertex table ⟨wK(q), Pv(t, k)⟩ stays exact, because it is per query (b, i), not per atom, and it carries the matched-key
    mechanism.
- **Interval dots.** The midpoint–radius products use the Hölder bound Σ|m_e|r_e ≤ ‖m‖_∞‖r‖₁ (per-atom scalars), so each per-pair
  interval dot costs one 64-dimensional exact dot.
- **Validation is unchanged.** Brute-force exact network scores on 10⁴ stream-8 documents, the D1 adversarial sets, and a hill climb for
  violations. Any violation means STOP.
- **Re-pilot.** One query row with the real Lean checker, extrapolated as before. Above 30 CPU-hours the result is BLOCKED(cost); the
  ladder then continues to L2-B BLOCKED.

## Addendum K (after the R debug run; committed before any further run)
**Redesign R was abandoned.** A 20-document debug run (`results/explain/l2b-twin-s0-r-debug20.json`) found two things.
- *Soundness bug.* The first build had 3 adversarial "violations". All came from int64 overflow in sentinel products (BIG·BIG in the
  ball term). They were fixed by capping ρ at 2^30 as vacuous, and the re-run had 0 violations.
- *Vacuous bounds.* Median pair Δ was 253. The cause is R3: the leak-polytope directions have ‖P d_v‖ ≈ 12, against ‖Pκ‖ ≈ 3. The
  Cauchy–Schwarz numerator therefore drives L_lo to 0 on 16% of atoms, and ρ (hence R1) becomes vacuous. The exact vertex structure of
  the as-designed method is essential.

**Implementation change (method unchanged).** Every exact integer 64-dimensional dot product in the kernel checker is computed by Kronecker
substitution. The vectors are offset to be non-negative and packed as Σ (x_e + O)·2^{60e}, one in reversed order. One GMP multiplication,
a division and a modulus then give Σ (x_e + O)(y_e + O), and the offset correction uses precomputed sums. Coefficients must stay
< 2^60, which the checker verifies. Measured rate: 200k dots in 24.9 s (about 8k dots/s, about 145× the List encoding;
`results/explain/l2b-pilot.json`, kron entries). The bounds are the as-designed twin's (`build`), so the twin validation already committed
(`l2b-twin-s0.json`: 0 violations on 1.65·10⁷ random and 1.65·10⁵ adversarial pairs, plus a hill climb) applies. A re-pilot (one query row,
real checker) decides go/abort under the same 30 CPU-hour rule.

## Addendum G (re-pilot under addendum K; recorded before the full kernel run)
**Re-pilot: GO.** One query row (i = 30) was run with the real Lean checker (`lean/FiveAxioms/L2BCheck.lean`) and the real Δ̂ table. All
64 query atoms × 1 928 keys = 123 392 pairs were checked in a single `decide +kernel` theorem, in 41.9 s, about 0.32 ms per pair.
Per-pair cost first profiled at about 16 ms when each query atom was its own theorem. Grouping a row into one theorem lets the kernel
share the key-side work, which brings the cost down to the figure above. The checker's arithmetic is unchanged.

Extrapolation to all checks:

| Checks | Estimate (CPU-h) |
|---|---|
| Pairs, 6.57·10⁶ over rows 1..56 | 0.6 |
| Atom checks | 1.0 |
| Per-atom summary hints | 0.8 |
| Vertex and vertex-summary checks | 0.2 |
| Weight columns | 0.2 |
| **Total** | **≈ 2.8** |

This is under the 30 CPU-hour rule, so the full run goes ahead (`results/explain/l2b-pilot.json`, `repilot`).

**Checker hardening (stricter only, disclosed).** Range/shape (`ok`) checks were added on:
- every recomputed weight box;
- the LN1 box and the g ⊙ P v box of each vertex;
- the LN2-output and g ⊙ Pκ boxes of each atom.

These checks only reject; they never accept more. The proof needs them, because the Kronecker identity requires in-range coefficients.

**Proof structure.** The proof is generic in the certificate data, with `propext`, `Classical.choice` and `Quot.sound` only
(`lean/FiveAxioms/L2BGlue.lean`, `L2Data.l2b_sound`). It states: if every check holds, then `X.L2Stmt` holds for the weights and the
Δ̂ table the data denotes. The instance is `lean/FiveAxioms/L2B/Main.lean`. It discharges the checks by `decide +kernel` in
130 generated modules (`analysis/x_l2b_kmods.py`).

## Addendum H (memory correction to the re-pilot; recorded before the sequential kernel run)
**The re-pilot's memory figures were wrong.** The probe harness sampled the RSS of the `lake env` wrapper, the first process matching
the file name, not of the `lean` child. The true peak for one `decide +kernel` theorem over this data is 12.3–13.8 GB:

| Probe | Peak | Time |
|---|---|---|
| Row 30: 1 query atom | 12.3 GB | 77 s |
| Row 30: 64 query atoms, keys j < 8 | 13.8 GB | 102 s |
| Row 30: 64 query atoms, all keys | 13.8 GB | 87 s |
| `chkAS` at j = 0: 8 atoms | 8.8 GB | 57 s |
| `chkAS` at j = 0: 64 atoms | 12.6 GB | 70 s |
| `chkVert` (single) | 2.1 GB | about 2 s |

Nearly all of the cost is a fixed per-theorem overhead from the shared hint tables, not from the per-pair work, so splitting theorems
further does not help.

**Consequences.**
- The first full build (2 modules in parallel, alongside the A8 seed builds) was OOM-killed (exit 137) on a 15 GB machine. It
  produced no false acceptance: a killed module produces no olean.
- The run is now strictly sequential (`-P 1`), worst case (Row56) first, with nothing else running. It logs wall time and true peak RSS
  per module.
- Time estimate: 130 modules × about 100 s ≈ 3.6 h wall, still far below the 30 CPU-h abort line.
- No checker or statement change.

## Addendum I (corrected pilot ⇒ abort for N = 56; shrink to N* = 30; recorded before any run it governs)
**What went wrong with the re-pilot.** Probes are now exit-code-checked and sample the true `lean` RSS (`results/explain/l2b-pilot.json`,
`repilot_corrected`). Under that harness the addendum-G result does not hold up:
- The 41.9 s row-30 "pass" was a silent OOM kill: its peak sat at the cgroup limit of about 13.7 GB. It is **retracted**.
- The real cost is about 15–25 ms per pair (25 ms used conservatively).
- Memory retained within one theorem is about 3–5 MB per pair.
- `chkQM`, which recomputes all 4 032 atom chains in one boolean, cannot fit in memory.

**Abort rule (PREREG_L2).** The full statement (N = 56: 6.57·10⁶ pairs) extrapolates to about 54 CPU-h, above the 30 CPU-h line. Both
pre-registered redesigns were already used (addendum R). So, per the pre-registration, **L2-B at N = 56 is BLOCKED(cost)**.

**Ladder rung "shrink" (A10 escalation ladder).** The row range is reduced to the largest N whose conservative estimate is at most
20 CPU-h, a 1.5× margin under the cap. The cost of N is:
- pairs: 64·(32N(N+1) + 8N) at 25 ms each;
- AS hints: 64·(N + 1) at 5.5 s each;
- everything else: 2.9 h fixed.

N = 31 comes to 20.2 h and **N = 30 to 19.3 h, so N\* = 30**. The statement changes only in N, via AMENDMENT-REQUEST L2B-N
(`state/DECISIONS.md`). `FrozenX.a0_l2b` (N = 56) is marked AMENDED-PENDING; `FrozenX.a0_l2b_30` is declared before its proof.

**Implementation changes needed to fit memory (method unchanged, disclosed).**
1. `qvOf a b j` becomes a lookup in a per-atom query-box hint table. `chkAtom` checks that the hint equals the recomputed chain query box,
   so the hint is verified, not trusted. `chkQM` then sums hints instead of recomputing chains.
2. Theorems are split so that each one stays at or below about 512 pairs, 4 atoms or 8 vertices. Up to 3 run in parallel.
3. The generic theorem is stated for any N ≤ 56 (`Ok N`, `RowOk N`).

Δ̂, φ, the bounding method and the arithmetic are unchanged.
