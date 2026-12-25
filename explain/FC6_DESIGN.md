# FC6 design: certified tables and the Lean evaluator of FC-DEF-E (M′₂)

Status: DESIGN (2026-12-24). Nothing here is a result. The rung, E's formula (`fiveax/fc/dsl.py`, sha 540a49db…) and the frozen
table semantics (`dsl_tables.build`) are unchanged. Every choice below is about how to *prove* what E already computes.

## 1. What has to exist for `fc5_s : FC5Stmt θ_s V_s E_s I*` (FC-A4 condition 1)
1. `θ_s : L3W 8 63 64`: exact dyadic weights for seeds 0 and 1.
   - Seed 0 extends the existing `L2B.D0.θ` with `Wv2, Wo2, gf, bf, U`.
   - Seed 1 needs its layer-2 data generated with the same exporter (A8 has the layer-1 data for seeds 0–4).
2. `V_s : Fin 64 → Fin 16 → ℚ`: the stored projection (FC-A3).
3. `E_s : (Fin 63 → Fin 8) → Fin 63 → ℚ`: a computable rational evaluator. It is line-for-line the algorithm of `dsl.E_dsl`,
   on rational intervals with outward rounding to dyadics at precision `P`. M′₂'s own intermediates (`a1, s2, sm, am, sy, m`)
   are computed inside E_s from θ_s and V_s by a rational interval forward pass, as `dsl_tables.mech_iv` does in float.
4. `fc_tables_s : TablesCertified θ_s V_s tb_s`: `decide +kernel`, chunked. Every table entry `p` with table radius `r` satisfies
   `|p − exact| ≤ r`, where `exact` is the real quantity defined from θ_s and V_s (§2).
5. `fc_sound : TablesCertified θ V tb → FC5Stmt θ V (E tb) I*`: one symbolic proof. It composes the FC5 lemmas (`fc5_point`,
   `attn_lin_upper`, `vec_sum_le`, `lp_dual_le`, `ratio_le_vertex`, `box_*`, `bilin_split`, `bilin_tail_le`, `ln0_diff_nrm`,
   `opnorm_of_cert`) with soundness lemmas for each interval primitive.
6. `fc5_s` follows from 4 and 5. Files 1–4 are put in the protected, hash-pinned list (a human applies that, as for X-REG).

## 2. Table inventory and certified meaning (per seed)
Notation: `e0(x,j) = E_x + P_j`, `v1(x,j) = u(x,j) Wv Wo` (layer-1 value at its own atom, LN1 inside u), `R1(a,b,j) = e0(b,j) + v1(a,j−1)`.
`cent` is centring and `P = I − 11ᵀ/64`.

| table | key | entries | exact meaning (real) | needs |
|---|---|---|---|---|
| `H_f`, f ∈ {al, be, pV, Fq, Fr, qy} | (x, j) | 8·63·r_f | `cent(e0(x,j)) · F_f[:,k]` | exact ℚ |
| `V_f` (same frames) | (x, j) | 8·63·r_f | `cent(v1(x,j)) · F_f[:,k]` | LN1 √ enclosure |
| `nRa` | (a, b, j) | 4032·16 | `ln0(R1) · al[:,k]` | LN √ |
| `sR`, `nPR` | (a, b, j) | 4032 | `σ(R1)`, `√(64(σ(R1)² − ε))` = ‖cent R1‖ | √ |
| `nEt2` | (a, b, j) | 4032 | `‖(Q2 − q_tok − q_pos − Er) Wk2ᵀ ⊙ g2‖` (rank-16 query tail through keys) | √, uses V_s |
| `psi1` | (x, j) | 504·16 | `ln0(e0) U1[:, :16] ⊙ S1[:16]` | LN1 √ |
| `nv1` | (x, j) | 504 | `‖cent v1 − c1‖`, `c1` a stored centre | √ |
| frames `F_f` | — | 64·r_f | `al, be, pV, qy` stored; `Fq = g2 ⊙ Wv2Wo2 P q`, `Fr = g2 ⊙ Wv2Wo2 r` derived | exact ℚ |
| `sA, sV, cq, cr` | — | ≤ 32 | stored factors; `cq, cr = b2 · Wv2Wo2 (·)` | exact ℚ |
| `s17c, sV17c, s117c` | — | 3 | op-norm bounds of the rank-16 tails of `A0`, `MV`, `M1` | Gram certificate (`opnorm_of_cert`) |
| `orth1, orthV` | — | 2 | `‖Q1‖²_op, ‖qV‖²_op ≤ 1 + 1e-9` | Gram certificate |

Total ≈ 173,959 rationals per seed, as in the FC3 description length.

## 3. Finding: the frozen table radii need about 2^-50 precision
FC3 freezes one radius per table at float64 rounding level: the maximum radius is 7.2e-14 (seed 0) and 6.6e-14 (seed 1),
`results/explain/fc3-dsl-s*-r16.json`. A Lean certificate must enclose each exact value inside `[p − r, p + r]`.
- The L2-B box library (`L2BCheck`, P = 26, radius ≥ 2^-26 ≈ 1.5e-8) cannot certify these radii.
- **Choice:** FC6 uses a new box library at P = 64. Kronecker packing still applies: the kernel's Nat operations are
  GMP-backed, and the cost grows with operand size, not with entry count.
- **Rejected:** (a) re-running FC3 with larger radii, which would change E's frozen tables after the freeze; (b) reusing P = 26
  boxes, which is not sound for these radii.
- If a table entry still cannot be certified at P = 64, that entry is BLOCKED and logged. Its radius is not widened silently.

## 4. Lean evaluator `E_s`
- **Intervals:** `⟨lo, hi⟩ : ℤ × ℤ` at scale 2^-P (P = 64), outward rounding by floor/ceil division.
  - exp: `ExplainDefs.expLo/expHi` (sound: `expInterval_sound`), with range reduction by the row maximum, as dsl does.
  - √: integer `Nat.sqrt` with a ±1 correction (`lo² ≤ x ≤ hi²` checked).
  - Sorting (vertex / LP): insertion sort over ≤ 63 keys. The soundness lemmas (`ratio_le_vertex`, `lp_dual_le`) hold for any
    threshold, so the proof does not depend on sort correctness. Only the computed value must be an upper bound.
- **Mirror:** a Python rational mirror of `E_s` (`fiveax/fc/e_mirror.py`, exact integer arithmetic, transliterated from the Lean definitions) makes FC7's "Lean E equals twin
  E exactly" checkable. The float `dsl.py` stays the frozen definition. Lean E ≥ dsl E is not required; Lean E is what the
  theorem states, and FC7 reports the difference between the two on the audit contexts.
- **Decision-relevant check (FC7):** Lean-E coverage on the audit sample is reported next to dsl-E coverage. Any `≤ 0.5` flip
  between the two is reported. Decision looks use the dsl E as pre-registered.

## 5. Proof obligations: dsl line → lemma
| dsl quantity | meaning | lemma(s) |
|---|---|---|
| `h1proj`, `nh_*` | `ln0(h1_j)` projections, with `h1_j = e0 + ∑ a1 v1` | `L2Data.cent_decomp`-style linearity, tables H/V |
| `ctr` | rank-16 part of the score gap | `bilin_split` |
| `nPl`, `nu` | `‖n_h − n_R‖` | `ln0_diff_nrm`, `vec_sum_le`, `opnorm_of_cert` (orth1, s117c) |
| `rho` | score-gap tail | `bilin_tail_le` (s17c), `nEt2` |
| `sp, rp`, `Alo/Ahi`, `hi_/lo_` | network attention box | `exp_box`, `box_upper`, `box_lower`, `csm_add_row` |
| `pu, pd, tv, dev` | `|Δa_j|` bounds, TV | `attn_lin_upper` |
| `nvd`, `nPD` | `‖∑ Δa_j cent V_j‖` | `vec_sum_le` (centre `φ̄`), `opnorm_of_cert` (orthV, sV17c) |
| `gj`, `Lab` | L bound | `ratio_le_vertex`, `attn_lin_upper` |
| `wv`, `up_`, `dn_` | W bound | `lp_dual_le`, `ratio_le_vertex`, `attn_lin_upper` |
| `rho2`, `G`, `E` | final | `rho_le`, `fc5_point` |

## 6. Cost plan and chunking
- **Pilot first:** one H-table family and one V-table family at P = 64, to measure kernel seconds and RSS per 1,000 entries.
  The pilot then sets the chunk size so each module stays ≤ 5 GB and ≤ 0.5 CPU-h.
- **Abort rule** (FC_PLAN B3): more than 15 GB or more than 2 CPU-h per theorem after chunking marks that seed's table certification
  BLOCKED(cost), with the generic proof still reported.
- **Order:** P = 64 box library and its soundness → θ_s, V_s data → H, V tables → atom tables (nRa, sR, nPR, nEt2) →
  Gram certificates → psi1, nv1 → E_s evaluator plus the Python mirror → fc_sound composition → fc5_s.

## 7. Pilot result (2026-12-24, seed 0, table `H_al`, `analysis/fc6_pilot.py`)
Exact integer check `|p/B − (64·cent e0)·al_k / A| ≤ r` under `decide +kernel`, scales 2^-73 / 2^-64 / 2^-67:

| layout | atoms × 16 entries | wall | peak RSS |
|---|---|---|---|
| Int-literal lists, one theorem | 63 | 16 s | 4.7 GB |
| Int-literal lists, one theorem | 252 | 67 s | 12.1 GB |
| packed Nat literals, one theorem | 252 | 53 s | 11.8 GB |
| packed Nat literals, 16 atoms per theorem | 252 | 48 s | **2.9 GB** |

Peak memory is set by the size of a single theorem's reduction, not by the size of the literals. Chunks of 16 atoms per theorem
keep each module under 3 GB. At about 12 ms per entry, the exact (H-type) tables cost about 35 CPU-min per seed. The tables that need
√ enclosures (V, atom tables) are expected to cost 3–10× more per entry, which the next pilot will measure.

## 8. H and V tables certified (2026-12-24, seeds 0 and 1)
**Run condition.** The frozen FC3 tables come from `FC_IV_LONG=1` (x87 80-bit interval arithmetic; `FC_DEF_E.md`). A build without it
gives different tables: max radius 1.47e-10 (nEt2) against the frozen 7.158e-14 (seed 0) and 6.608e-14 (seed 1). Both generators
(`analysis/fc6_htab.py`, `analysis/fc6_vtab.py`) refuse to run without the variable, and they assert the frozen max-radius
fingerprint from `results/explain/fc3-dsl-s{s}-r16.json`. Every value converts exactly (`np.longdouble.as_integer_ratio`).

**Radius.** Each Lean bound is `RADN / 2^(…)` with `RADN = ⌈r · 2^(…)⌉`, so it is at least the frozen `r` and exceeds it by less than
2^-200. The theorems state the Lean bound. `results/explain/fc6-{h,v}tab-s{s}.json` hold every `RADN` and scale.

**H tables** (`FC/HSem.lean`, `FC/T{s}/HTab.lean`). `H_f_sound x j k`:
`|H_f(x,j)_k − cent(e0_θ(x,j)) · F_f[:,k]| ≤ RADN/(64·2^sx·2^SA·2^SB)` for the six frames al, be, pV, qy, Fq, Fr (16/16/16/16/16/8 columns),
all 504 atoms. The frames come from θ_s: `FQ_ok_k` and `FR_ok_k` are kernel equalities `Fq = g2 ⊙ (Wv2 Wo2 col)`.

**V tables** (`FC/VChk.lean`, `FC/VSem.lean`, `FC/VRow.lean`, `FC/T{s}/VTab.lean`). Exact form:
`cent(v1) · F_k = N/σ1 + C`, with `G_k = Wv Wo cent(F_k)` (kernel equality `G_f_ok_k`), `N = Σ g1 cent(e0) G`, `C = Σ b1 G`.
σ1 is bracketed by `chkSig` (squares compared as integers, scale 2^-128, `sig_bracket`), and the entry is checked at both ends
(`endpoint_real`). Monotonicity in 1/σ (`between_endpoints`) covers every σ in the bracket. `vrow_sound` assembles these, and
`V_f_sound x j k` states `|V_f(x,j)_k − cent(L2W.v1 θ_s x j) · F_f[:,k]| ≤ RADN/2^(SB+aC+aN)`.
The weight lists in the V modules are kernel-equal to θ_s's (`WV1_eq`, `WO1_eq`, `G1_eq`, `B1_eq`).

**Cost** (4 cores, two modules at a time; 32 atoms per theorem, 4 theorems per module):

| family | modules (both seeds) | CPU (sum of module wall) | peak RSS |
|---|---|---|---|
| H | 76 | 23 min | 3.55 GB |
| V | 62 | 29 min | 3.73 GB |

`#print axioms FiveAxioms.FC.T0.V_Fq_sound` and `…H_Fq_sound` give `[propext, Classical.choice, Quot.sound]`.

**Also added:** `FC/Iv.lean`, interval sub, reciprocal and square root on `X.Iv` with soundness (`iv_mem_recip`, `iv_mem_sqrt`).
The atom tables, ψ1, nv1 and the E_s evaluator use these.

**Next:** the atom tables (nRa, sR, nPR, nEt2), the Gram certificates, ψ1, nv1, then E_s and fc_sound.

## 9. R-atom tables certified (sR, nPR, nRa; seeds 0 and 1)
Atom `(a, b, j)`, `R1 = e0(b, j) + v1(a, i)`, `i = j − 1` in ℕ (the `prv` of `L2W.R1`; `R1θ` is that function).
**Exact form.** `cent R1(t) = Y + tW` with `t = 1/σ1(a, i)` in `[2^Q/hi, 2^Q/lo]` (the V-table σ1 bracket), `Y = X0/2^SS`
(`mkX0`: `cent64 e0(b, j)` plus `cent64(b1 Wv Wo)`, both exact), `W = x1/2^sN` with `x1 = cent64((g1 ⊙ cent64 e0(a, i)) Wv Wo)`
stored per (a, i) and kernel-equal to that definition (`NX_rows`).
**Checks per atom (`chkRCore`, integers only).** (1) `‖W‖ ≤ wb/2^Q` by squaring; (2) the triangle inequality across the t interval
brackets `‖cent R1‖` in `[nl, nh]/2^Q`; (3) squaring brackets `σ(R1) = √(‖cent R1‖²/64 + ε)` in `[sl, sh]/2^Q`; (4) the stored
`nPR`, `sR` lie within their frozen radii of the brackets; (5) `nRa_k = (Y + tW)·al_k / σ(R1)` is bilinear-monotone in `(t, 1/σ)`,
so four corner checks bound it. `rcore_sound` proves the real statement from these; `rrow_sound` instantiates it with θ_s.
**Statement** (`FC/T{s}/RTab.lean`, `R_sound a b j`): `|nPR − ‖cent R1θ‖| ≤ R_RN/2^SBn`, `|sR − σ(R1θ)| ≤ R_RS/2^SBs`,
`|nRa_k − ln0(R1θ)·al_k| ≤ R_RA/2^SBa` for all 4032 atoms and k < 16.
**Python mirror.** `analysis/fc6_rtab.py` runs every integer check exactly before emitting (all 4032 atoms, both seeds pass).
**Cost** (two modules at a time): 164 modules (both seeds; x1 rows 8 atoms per theorem, records 16 atoms per theorem), 103 CPU-min,
peak 4.57 GB per module; `RTab` 67 s. The first build used 32 atoms per theorem and peaked at 11.3 GB on the x1 modules; it was
stopped and the chunking reduced before any result was used.

## 10. ψ1 and nv1 tables certified (seeds 0 and 1)
Atom `(x, j)`. `psi1_k = ln0(e0)·UQ_k`, `UQ_k = U1[:, k]·S1[k]` (exact integer products of the FC2 factors): checked at both ends of
the σ1 bracket (`psi_sound`, monotone in 1/σ). `nv1 = ‖cent v1 − c1‖` with `c1` the twin's fixed centre (stored exactly):
`cent v1 = CC/2^sC + t·x1/2^sN`, so the same triangle bracket (`tri_sound`) applies. `prow_sound` gives both against θ_s;
`P_sound x j` (`FC/T{s}/PTab.lean`) states them for all 504 atoms.

## 11. Gram certificates (seeds 0 and 1)
**What is certified.** These are operator-norm bounds `‖X v‖ ≤ c‖v‖` for the five tail matrices of FC-DEF-E:
- `A0m θ − AL·diag(sA)·BEᵀ` (`gramA`);
- `MVm θ − (PV·diag(sV))·QVᵀ` (`gramV`);
- `M1m θ − UQ·Q1ᵀ` (`gram1`);
- the stored factors `QV` and `Q1` (`gramQV`, `gramQ1`, against `√orthC`).

Here `A0m = (1/8)·P g2 Wq2 Wk2ᵀ g2 P`, `MVm = g2 Wv2 Wo2 P` and `M1m = g1 Wv1 Wo1 P` (`GAlg`), with P the centring projection.

**Certificate** (`GChk.chkGramRow`, `GSem.gram_sound`). With X stored exactly as integers (`XT`), a stored integer matrix L, and the
exact Gram residual `M = c²I − XᵀX − LLᵀ` at a common scale, every row is checked to be weakly diagonally dominant with a
nonnegative diagonal, `Σ_j |M_ij| ≤ 2 M_ii`. Then M ⪰ 0, so `XᵀX ⪯ c²I`. L absorbs the bulk of `c²I − XᵀX` (a rounded Cholesky
factor), so only the small rounding residual must be dominated. Integers only; `decide +kernel` per row block.
**θ form** (`GAlg`: `certA`, `certMV`, `certQ`). Kernel-checked row identities tie the stored X rows to `θ_s`'s lists
(`Y*`, `Z*`, `X*r` modules), so each statement is about `θ_s` itself.

## 12. nEt2 certified (seeds 0 and 1)
**Algebra** (`FC/EAlg.lean`, `vEt_eq`). With `Dq = Q2 − q_tok − q_pos` and `Er = Dq V Vᵀ` (FCDefs `qM2`), the key-side image
`vEt_c = g2_c Σ_f Wk2_cf (Dq − Er)_f` equals `nZ · Mr_c`: `nZ` is the double-centred LN2 grid
`n(a,b,i) − mean_(a',i') n(a',b,i') − mean_(a',b') n(a',b',i) + mean n` (the `b2` terms cancel exactly), and
`Mr = diag(g2) Wq2/8 (I − V Vᵀ) Wk2ᵀ diag(g2)` (`Mr_alt`).
**Pass 1** (`E_k` modules). `y(a,b,i)_c = ln0(R1)·M~_c`, with `M~` = `Mr` rounded to 2^-80 (`chkMTc`, kernel against the exact
253-bit chain `mtCol`, `mtCol_real`), is certified by the R-atom corner checks with `al` replaced by the 64 columns of `M~`
(radius `RY/2^110`, RY = 2). The rounding costs `|ln0(R1)·(Mr − M~)_c| ≤ ‖ln0‖·8·2^-81 ≤ 2^-75` (`nrm_ln0_le`, `dot_small`).
**Pass 2** (`ESab_*`, `ES_*`, `EZ_*`). The sums `S_ab = Σ_i y`, `S_b`, `S_i`, `S_all` are kernel-checked; `Ẑ = 4032 y − 8 S_b − 63 S_i + S_all`
is exact, and `‖Ẑ‖/(4032·2^SBy)` is bracketed by squaring. `vEt_near` bounds `|‖vEt‖ − ‖Ẑ‖/(4032·2^SBy)| ≤ 32 ε`,
`ε = RY/2^SBy + 2^-75`, and `e2_sound` closes against the frozen radius (`etab_generic`).
**Statement** (`E_sound a b i`, `FC/T{s}/ETab.lean`): `|nEt2(a,b,i) − ‖vEt θ_s V_s a b i‖| ≤ E_RE/2^SBe` for all 4032 atoms.
**Radius.** `E_RE/2^78` equals the frozen float radius exactly (7.158e-14 seed 0, 6.608e-14 seed 1; both are dyadic). The approximation error of the two passes is `32ε ≈ 8.5e-22`.
**Cost:** 185 modules per seed, about 2.5 CPU-h, peak 4.9 GB. Generator `analysis/fc6_etab.py` (exact Python mirror of every check); summaries in `results/explain/fc6-etab-s{0,1}.json`.

## 13. The E_s instances (FC-A4 condition 1)
`FC/T{s}/EInst.lean` is generated by `analysis/fc6_einst.py`, which reads every scale from the seed's certified files and asserts
their mutual consistency. It defines the inputs `D_s : EIn`:
- the stored columns as exact dyadics;
- the H, V, P, R and E tables as intervals (centre ± certified radius, rounded outward at 2^-64);
- the Gram constants.

It proves `hyp_s : EHyp 64 θ_s V_s D_s` from the certified theorems and states the instances:
- `E_s := Es 64 θ_s V_s 8 D_s`, the frozen evaluator of `FC/EInst.lean` (generic part: `Es`, `Es_sound`, `Es_FC5`);
- `fc5_s<s> (imax) : FC5Stmt θ_s V_s E_s imax`;
- `fc5m_s<s> (imax) : FC5MarginStmt θ_s V_s E_s imax` (`margin_of_bound`; `with_reducible exact`, because the
  elaborator would otherwise whnf the concrete `Real.lt` conclusion and evaluate the network).

The statement holds for every imax, so `I*` (30 or 56) is the reviewer's choice at registration. **Check:**
`analysis/fc6_certs.sh` compiles the aggregators and the instances and prints the axioms
(`results/explain/fc6-certs.txt`): seeds 0 and 1 use only propext, Classical.choice, Quot.sound
(both `fc5_s0`/`fc5m_s0` and `fc5_s1`/`fc5m_s1`, with `hyp`, `R_sound`, `P_sound`, `E_sound` and the five Gram theorems).
**Not yet established here:** whether `E_s` takes its computed value or the fallback `Bfb` (flags `atomsOK`, `fwdOK`, `posOK`) on the
audit contexts. The theorem holds in both cases; the value comparison is FC7.
