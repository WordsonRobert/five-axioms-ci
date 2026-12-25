# FC7 design: kernel evaluation of E_s

## 1. Scope and gating
FC_PREREG §5: "Kernel audit (FC7): 64 contexts per seed, picked by `h_1`, all positions 1 … I*. Lean-evaluated E equals twin E
exactly as rationals." `h_1` is the DECISION look-1 seed, and a look is consumed as soon as any sample is drawn (with I* written
to the ledger first). Drawing the audit contexts therefore waits for the human (FC8 gate).

What runs now, on DIAGNOSTICS stream 8 only (unlimited use):
- the machinery that proves `Es 64 θ_s V_s 8 D_s c i = v` in the kernel for a given context `c`;
- validation of that machinery against the Python mirror `fiveax/fc/e_mirror.py` on a few stream-8 contexts.

The audit itself is then a mechanical run on the h_1 contexts.

## 2. Why the direct approach fails
- `decide +kernel` on `atomsOK (mkAtoms 64 θ0 V0 8)` used more than 12 GB in 78 s (2026-12-24 probe).
- Pilot (`WIP/FC7Pilot*.lean`), one 64×64 stage `vmI u θ.Wq`:

| form | kernel time |
|---|---|
| original ℚ definitions | 12 s |
| integer `dotZ` (Finset sums), packed digits | 1.6 s |
| integer loop, Int arithmetic | 2.4–3.3 s |
| integer loop, Nat arithmetic | 2.1 s |
| Kronecker product, 4 GMP multiplications | 0.058 s |

- The kernel costs about 15–25 µs per arithmetic step whatever the operand size, and accelerates Nat `* / %` on literals.
  So the cost is the number of steps, and a whole dot product must become one multiplication.

## 3. Kronecker dots
- With base `B = 2^w`, `A = Σ_k a_k B^k` and `R = Σ_k m_k B^(n−1−k)` (all `a_k, m_k ≥ 0`, `n² · max a · max m < B`):
  `(A·R / B^(n−1)) % B = Σ_k a_k m_k`.
- **Proof idea:** split `A·R` by `k' < k`, `k' = k` and `k' > k`. The lower part is `< B^(n−1)` and the upper part is a multiple of `B^n`.
- **dotQ / vmI** with dyadic weights `m/2^s`: `Σ tlo = Σ lo·m⁺ − Σ hi·m⁻`, and `Σ thi = Σ hi·m⁺ − Σ lo·m⁻`, where `m⁺ = max(m, 0)` and `m⁻ = max(−m, 0)`.
  Interval ends are stored with an offset (nonnegative), and the offset is subtracted once per output.
- **dotI** (interval × interval). Intervals are stored as canonical ± parts. With `I = [a, b]` and `J = [c, d]`:

  ```
  clo(I, J) = a⁺c⁺ − b⁺c⁻ − a⁻d⁺ + b⁻d⁻
  chi(I, J) = b⁺d⁺ − a⁺d⁻ − b⁻c⁺ + a⁻c⁻
  ```

  These hold unless both I and J straddle 0 (case check over the nine sign classes, §6). Each sum is one Kronecker dot.
  The precondition `Σ a⁻b⁺ = 0` (no straddler in I) or `Σ c⁻d⁺ = 0` is also one Kronecker dot.
  Canonicity of the stored parts is `Σ x⁺x⁻ = 0`, again one dot.
- **O(64) stages** (LN, ellI, softmax): `decide +kernel` on the original definitions, with literal inputs read from packed Nats.

## 4. Staged literal proof
- Python (the mirror) writes every intermediate as a packed literal: atoms per seed; forward pass, ECtx and PQ per context.
- Lean proves each stage `stage(inputs as literals) = output literal`, using generic lemmas plus `decide +kernel` on the check.
- The stages then compose by rewriting (memo lemmas, funext) into `mkAtoms 64 θ_s V_s 8 = A_s`,
  `fwd … c = F_c`, `mkCtx … = C_c` and finally `Es 64 θ_s V_s 8 D_s c i = v` with `v` the mirror's exact rational.

## 5. Cost estimate (per seed)
- **Atoms:** 504 + 4032 vectors. The LN stages take about 0.6 s per vector (decide); the matrix stages use Kronecker.
  Total about 1.5 CPU-h.
- **Forward pass:** 12k interval dots per context by Kronecker, plus 126 LN, plus softmax rows. About 3 CPU-min per context.

## 6. Sign classes of clo
Write `I = [a, b]` and `J = [c, d]`, with `a ≤ b` and `c ≤ d`. `x⁺ = max(x, 0)`, `x⁻ = max(−x, 0)`.

| I | J | true clo | formula |
|---|---|---|---|
| ≥ 0 | ≥ 0 | ac | a⁺c⁺ |
| ≥ 0 | ≤ 0 | bc | −b⁺c⁻ |
| ≤ 0 | ≥ 0 | ad | −a⁻d⁺ |
| ≤ 0 | ≤ 0 | bd | b⁻d⁻ |
| straddles | ≥ 0 | ad | −a⁻d⁺ |
| ≥ 0 | straddles | bc | −b⁺c⁻ |
| ≤ 0 | straddles | ad | −a⁻d⁺ |
| straddles | ≤ 0 | bc | −b⁺c⁻ |
| straddles | straddles | min(ad, bc) | ad + bc (wrong): excluded by the precondition |

`chi(I, J) = −clo(I, −J)` gives the chi formula.

## 7. Stage pilot with proof (2026-12-25)
`analysis/fc7_pilot_stage.py` generates a file proving `∀ f, vmI u W.θ0.Wq f = q1 f` for atom (0, 0) of seed 0 through
`chkVm_sound` (`FC/KVec.lean`). Axioms: propext, Classical.choice, Quot.sound. Base `B = 2^200`, digit bounds `2^90`.

| part | kernel time | frequency |
|---|---|---|
| Kronecker stage check (8 products × 64 columns) | 0.22 s | per stage |
| weight validity (bounds, canonical ± parts) | 0.77 s | once per matrix |
| weight-list bridge `θ.Wq a f = wP … a / 2^36` | 6.1 s | once per matrix |
| input bounds | 0.015 s | per literal vector |

The atom stage `Q2` (4032 vectors) is therefore about 15 CPU-min per seed. The matrix-wide (block) Kronecker form of §3
would cut the per-stage check further if needed.

## 8. Per-position stage (2026-12-25)

`Epos 64 θ0 D F C c i` with literal F, C and sparse literal D (only `nRa`, `sR` at the atom read by position i, plus
`psi`, `nv1`, `cq`, `cr`) reduced in one `decide +kernel`:

| position | result |
|---|---|
| 3 | 21 s, 6.1 GB peak |
| 28 | killed at 10 GB after 57 s |

The kernel shares no work between the `let`s of `mkPQ` (each `memo1` field is re-entered by every later field that
reads it), so cost grows faster than the O(i²) of the LP and vertex steps. `FC/KPQ.lean` states each of the 20 `mkPQ`
fields through the other fields (`pq_sp` … `pq_sy64`), `PQ.ext'`, and `Epos_m` (readout `mI` replaced by a
literal `m`). The generator `analysis/fc7_pilot_pos.py` emits one `decide +kernel` per field (`t_sc`, `t_rv`, `t_Al`,
…, `t_pos`, `t_max`) and assembles `hQ : mkPQ … = Ql` and `epos : Epos … = some v`.

Result: positions 3 and 28 of stream-8 doc 0 together in 66 s of type checking (78 s wall, 6.5 GB peak, dominated by
loading the T0.EInst environment); both `epos` theorems use only propext, Classical.choice, Quot.sound; values equal the
Python mirror (260132713154962483 and 354134328040747314). Estimated cost: about 30 s per position, about 30 min per context of 63 positions.

Still open before this is an audit: (a) prove the literal `Fl` = `fwd 64 θ0 (mkAtoms …) 8 c` (Kronecker rows), (b) `Cl`
= `mkCtx 64 D0 Fl c`, (c) the sparse `Dl` agrees with `D0` (each overridden field = the `D0` field: one `tQ`
evaluation per entry read), (d) `atomsOK`/`fwdOK`, then `Es = min (v / 2^64) Bfb`. The pilot runs on DIAGNOSTICS
stream 8 only.

## 9. Stage (c): context-independent D literal (2026-12-25)

`analysis/fc7_dlit.py` writes `FC/T0/DLit.lean`: `DL := { D0 with psi, nv1, cq, cr := literals }` and `DL_eq : DL = D0`.
- `psi` (8·63·16 entries, each a `tQ` decode in ℚ): one decision per token x, about 3 s each.
- `cq`, `cr`: the frames `QY`, `RQ` (computed lists) are first proved equal to literals; then
  `∑ g Wo2 f g · col g` (one decision per column, about 8 s), `∑ f Wv2 e f · (…)` (about 8 s per column) and
  `∑ e b2 e · (…)`, all exact dyadic rationals.
- A single decision over all rows was killed at 10 GB: the kernel keeps one cache per declaration, so rows are split into
  separate theorems and recombined by a `match` on `Fin`.

Compile 419 s, peak 5 GB; `DL_eq` uses only the standard axioms (`results/explain/fc7-certs.txt`). Per-context entries of
`nRa`, `sR`, `nPR`, `nEt` (one atom per position) are overridden per context, not tabulated (a full literal table is 20 MB).

## 10. Atom stage without intermediate literals (2026-12-25)

Writing every intermediate vector as a literal would need about 250 MB of Lean per seed. Instead:
- `FC/KPack.lean`: `pk4` packs an interval vector in the kernel (base 2^200); under the digit bound `okV` it decodes back
  (`ivP_pk4`), and `vmK` (Kronecker product on the packed form) equals `dotQ` against checked packed columns (`vmK_eq`).
- `FC/KChain.lean`: chains `uK → q1K, k1K, vaK → v1K → lRK → u2K → Q2K → dQK → coK → qMK` over a seed weight record
  `KW θ V` (columns packed in the kernel from the stored integer lists by one linear transpose, checked once per seed
  against the lists). Under `okA`, `okR`, `okM` they equal the `mkAtoms` fields (`q1_eq` … `qM_eq`); `qtok_of`,
  `qpos_of` turn per-position partial sums into `qtok`, `qpos`; `atomsOK_of`.
- Kernel cost per declaration grows with the work inside it (its caches are per declaration and keep every intermediate):
  64 `Q2` chains in one declaration were killed at 10 GB; 8 chains (one `a`, all `b`) take about 15 s and stay small. The
  first column packing by indexed list reads was O(64³) per matrix per declaration; the transpose fixed it (8 chains:
  22 s → 10 s).
- Per seed: `KW` (58 s), `L<t>` LN1 positivity (8 × 14 s), `Q<i>` (63 × about 150 s: checks and `Q2 = literal` per atom as
  integer pairs), `Agg` (`t_qtok`, `t_qpos`, `t_atomsOK`). Chunk files are generated build artifacts (not committed),
  regenerated by `analysis/fc7_atoms.py` inside `analysis/fc7_certs.sh`.

## 11. Per-context stage (2026-12-25)

`analysis/fc7_ctx.py` (generated modules in `FC/T0/C/`, compiled by `analysis/fc7_ctx.sh`):
- full integer-pair literal `DT` of the twelve column tables and `nRa`, `nPR`, `sR`, `nEt` (`analysis/fc7_dtab.py`,
  `DT_eq : DT = D0`), so per-context lookups never decode `tQ` in ℚ;
- the context's atoms by chain checks (`Al`, with `fwd_congr`), the forward pass field by field (`hF : fwd … = Fl`,
  `hOK`), the context data (`hC : mkCtx DT Fl c = Cl`), the positions as in §8, and
  `E<i> : Es 64 θ0 V0 8 D0 c i = min (v_i / 2^64) (Bfb θ0)` by `Es_of` (`FC/KFwd.lean`).
- Result, stream 8 doc 0 (seed 0): `E1` … `E30` proved, only propext, Classical.choice, Quot.sound
  (`results/explain/fc7-ctx/s8d0-lean.txt`); all 30 values equal the committed mirror run
  (`results/explain/fc7-mirror-s0.json`) exactly. Cost: literals 6 × 17 s; atoms 4 × 330 s; forward 4 × about 1040 s;
  context data 4 × 160 s; positions 6 × 130–270 s (5 per chunk, up to 7.3 GB; default now 3 per chunk). About 2 CPU-h,
  54 min wall at 2 jobs.
- Forward rows dominate (s1, sm, h1, y rows about 9 s each with `dotI` over `Finset` sums). Next optimisation: Kronecker
  (packed) interval dots for these rows via `dotI_kron` (FC/KVec.lean), with a plain fallback for rows where both
  factors straddle 0. At the current cost the 128 audit contexts (64 per seed) need about 260 CPU-h.

## 12. Packed dots and seed-level atoms (2026-12-25)

Measured on stream 8 doc 1 (seed 0): the slow forward rows (s1, sm, h1, y, about 9 s each) spent their time in `dotI`'s
interval arithmetic over ℤ (64 interval products and outward divisions per dot), not in list access (packed reads
alone: 8 s instead of 9 s).
- `FC/KDotP.lean`: a literal interval vector is stored packed (`Q4`, base 2^200; the right operand reversed, read by
  `ir`) with its straddle mask; `vOK`/`vOKr` check a vector once (digit bounds, canonical parts, lo ≤ hi, mask), and for
  checked vectors with disjoint masks `dotP_eq : dotI = dotP` (eight GMP multiplications). On the eight stream-8 contexts
  tried, for both seeds, no left operand (q1, qM, a1, am) has a straddling entry, so the generators require mask 0 there
  (`dotP_eq0`; a violation fails the generator's assertion, and the kernel check `vOK _ _ 0` would fail as well).
- The per-context forward stage stores `a1`, `h1`, `sm`, `am`, `y`, the LN fields as packed rows and `kx`, the `v1`
  and `V2` columns packed reversed; `hFa` rewrites `dotI` to `dotP` from eight once-per-context table checks.
  Result: doc 1, E1 … E30 proved (standard axioms), 78 CPU-min instead of about 120; forward rows 4 × 330–390 s instead
  of 4 × about 1040 s. Per row now: `dotP` rows under 0.6 s, softmax rows (`tA1`, `tAM`, i+1 exponentials) up to
  4.6 s, `tKX` 2.6 s, `tV2` 5.9 s. Position chunks (3 positions) 61–152 s.
- Atom rows then dominated (4 × about 420 s: `ta` about 13 s, `tm` about 14 s per position). `FC/KQM.lean` (`qM_eqL`)
  takes `qM a b i` from the seed stage's `okR` and `Q2K = literal` (`A.AggQ.cAll`), leaving two digit checks (`okL`):
  about 2 s per position. Stage V (`analysis/fc7_atoms.py --only V`, `A.V<k>`, `A.VAgg.hV`) checks `q1`, `k1`, `v1` of
  all tokens at every position once per seed (63 modules, about 100 s each, 4.9 GB) and stores them packed; a context
  only bridges its `v1` columns.
- `FC/KCtxP.lean` (`h1proj_P`): the context-data rows (`nhI`, `h1projI`: a 63-term dot of `a1` with a gathered table
  column) use `dotP` too, with the gathered columns packed per context and bridged to `DT` once per table.
- Result, stream 8 doc 2 (seed 0, all of the above): E1 … E30 proved, only propext, Classical.choice, Quot.sound
  (`results/explain/fc7-ctx/s8d2-lean.txt`), 38 CPU-min (one job): atoms 4 × 26 s, forward 4 × 240–300 s, context data
  4 × about 10 s, positions 10 × 69–156 s. At this rate the 128 audit contexts need about 80 CPU-h (plus stage V,
  about 1.6 CPU-h per seed), instead of about 260 CPU-h. Remaining per-context cost: positions (about 17 min) and the
  forward softmax/`kx`/`V2` rows (about 17 min).
- Seed 1: stage V proved (`results/explain/fc7-certs.txt`: `DL_eq`, `t_qtok`, `t_qpos`, `t_atomsOK`, `hV` for seeds 0
  and 1, standard axioms only); stream 8 doc 0 under seed 1: E1 … E30 proved (`results/explain/fc7-ctx/t1-s8d0-lean.txt`),
  40 CPU-min.
