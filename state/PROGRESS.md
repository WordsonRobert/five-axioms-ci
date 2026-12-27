# Progress
Bootstrap session (interactive, not the driver loop). See DECISIONS.md and TASKS.md.
- Lean library built; Comparator accepts 20 draft statements (Lean + nanoda kernels); a tampered statement was rejected.
- E6: 5 seeds at 1 024 docs and 5 at 16 384 docs on CPU. See FINDING-1..5 in DECISIONS.md.
- E7: candidate predictions for 14 conditions; regeneration is bit-identical. Not tagged.

## FC1 (2026-12-24): ceiling diagnostics, DIAG stream 8, 10⁴ docs, seeds 0/1. GO to FC2 (ceiling ≥ 0.85 on every rung)
Ceiling P[err ≤ 0.5] on clean pairs, s0 / s1:

| Rung | I* = 30 | I* = 56 | Mean err (I* = 56), s0 / s1 |
|---|---|---|---|
| M | 0.9995 / 0.998 | 0.9988 / 0.9977 | 0.106 / 0.101 |
| M′₁ | 0.9999 / 0.9998 | 0.9996 / 0.9996 | 0.096 / 0.088 |
| M′₂, M′₃ | 1.0 / 1.0 | 1.0 / 1.0 | 0.018 / 0.019 |

- M′₂ (rank-16 structural query term) removes about 83% of the mean error. M′₂ ≈ M′₃: the singular values of E_str fall after rank 14
  (relative 0.29 → 0.07).
- Adversarial sup (hill climb, I* = 30 / 56):
  - M: 1.77 / 2.62 (s0), 2.07 / 2.33 (s1);
  - M′₁: 0.78–1.27;
  - M′₂: 0.65–1.18.
  So sound E must exceed 0.5 somewhere at every rung.
- Heterogeneity tree (depth 4) explains R² ≈ 0.27 of err_M. The best single feature is σ_LNf.
Files: results/explain/fc1-ceiling-s{0,1}.json, script analysis/fc1_ceiling.py.

## FC2 (2026-12-24), float part: the ladder on DIAG stream 8, seeds 0/1
| Rung | Result | Evidence |
|---|---|---|
| R0 (M, L2-B pair intervals, box) | coverage 0.009, 0 violations | fc2-r0-s0.json |
| R1 (M, STR + norm leak bounds) | coverage 0.018; LN2 σ lower bounds go ≤ 0 | fc2-R1-s0-dev.json |
| Architecture cap, oracle widths | M 0.658, M′₁ 0.672, M′₂ 0.977, M′₃ 0.977 | fc2-oracle-s0.json |
| M′₁ | skipped: no interval-box E can reach 0.85 (oracle 0.672) | fc2-oracle-s0.json |
| **M′₂ (first passing rung)** | 20k docs = 1.12M clean pairs per seed, **0 violations**; coverage P[E ≤ 0.5] **0.892 (s0) / 0.896 (s1)**; P[E ≤ 0.75] 0.922 / 0.925; median E 0.065 / 0.064 vs median err 0.008 / 0.009 | fc2-M2-s{0,1}.json |
| M′₃ (reference) | 0.903 / 0.909 | fc2-M3-s{0,1}.json |

- Adversarial hill climb on err/E (60 climbs × 25 rounds, seeded with the A10 adversarial set): max 0.530 (s0) / 0.540 (s1), no violation (fc2-adv-M2-s{0,1}.json).
- **E (M′₂), each step a sound inequality:**
  1. Score gap up to a row constant: (n_h − n_R)ᵀ A n_j. The rank-16 part of A comes from 16 projections; the tail is ≤ s17(A)·‖n_h − n_R‖·‖n_j‖, with s17/s1 = 0.036.
  2. ‖n_h − n_R‖ uses the rank-16 layer-1 value coordinates (tail 2·s17·√d ≈ 0.13 per unit of leak mass).
  3. M′₂'s E_str tail is ≤ ‖g2 ⊙ Wk Etail_i‖·‖n_j‖.
  4. Attention: the exact Vertex-Softmax directional optimum (FC_PLAN §3.3c), min'd with the box LP.
  5. LN_f: a joint first-order term Σ(a − a′)(r·V − m·g/(dσ_y)) plus an explicit second-order remainder. The value subspace has rank 16 (tail ≈ 1e-4 relative).
- **Scripts:** analysis/fc2_{twin,rungs,oracle,m2,adv}.py and fiveax/fc/twin_float.py.
- **Still open for FC2:** the outward-rounded rational twin, which must agree with float within 1e-9 relative, and the DSL op/table accounting.

### FC2, rational part (2026-12-24)
- **Outward-rounded twin** (fiveax/fc/iv.py, fiveax/fc/twin_iv.py; 80-bit intervals via FC_IV_LONG=1). Each endpoint is a dyadic
  rational. The exact-identity quantities (R1, n_R, the E_str tail) are recomputed from the weights.
- **Op-norm certificates (interval Cholesky)** all pass, with margin 1e-10:
  - ‖A0 − Ã16‖ ≤ s17;
  - ‖M_V − Ṽ16‖ ≤ σ17;
  - ‖M1 − M̃1‖ ≤ σ17;
  - orthonormal frames ≤ 1 + 1e-9.
- **64 contexts per seed** (3,557 / 3,554 clean pairs): certified, 0 violations. The true error is enclosed and the float E stays ≤ the
  rational upper end.
  - Rational coverage P[E ≤ 0.5]: 0.897 (s0) / 0.911 (s1).
  - Decision flips: 0. Decision-scale agreement: 2.3e-9 / 2.4e-9.
  - The original 1e-9-relative criterion fails (7.2e-8 / 3.0e-6), for the reasons and with the minimal fix in AMENDMENTS FC-A2.
- **Assumptions:**
  - IEEE round-to-nearest for + − × ÷ √.
  - libm exp/expl error < 1 ulp, widened by 4 ulp (the A9 twin used 1e-9).
  - x87 80-bit extended precision for the reported run.
- **FC2 gate:** 0 violations ✓ (1.12M pairs per seed); coverage ≥ 0.85 ✓; agreement ✓ under FC-A2. **GO to Lean** (FC5/FC6 after FC3).

## FC3 (2026-12-24): ladder Pareto, FC-DEF-E frozen (stream 8 only)
- **Plan:** put E in DSL form (no length-64 op), check it against the FC2 interval twin, account DL/ops/tables, build the Pareto, freeze rung and E.
- **DSL vs twin:** `analysis/fc3_dsl.py SEED 64` (FC_IV_LONG=1).
  - 0 violations, max relative gap 2.2e-11 / 4.5e-10, 0 flips.
  - Coverage identical to the twin: 0.890 / 0.903 on 3,584 pairs.
- **DL and stats:** `analysis/fc3_dl.py SEED 20000`.
  - Ops 168,104 ≤ 254,016; tables 173,880 ≤ 258,048.
  - DL(E) 18.5 Mbit, DL(M′₂) 9.5 Mbit, DL(weights) 1.95 Mbit.
  - M′₂ coverage: 0.964 / 0.932 at I* = 30; 0.892 / 0.896 at I* = 56.
- **Pareto:** `analysis/fc3_pareto.py` → fc3-pareto.json / .png. M′₂ is frozen (`explain/FC_DEF_E.md`). Tests: `tests/unit/test_fc_dsl.py` (4 passed).

## FC5 (Lean generic fc_sound): plan
- **Lemma tree** (lean/FiveAxioms/FC/*):
  - (a) LP.lean: LP duality and the threshold vertex [done];
  - (b) the softmax box from score intervals (closed form);
  - (c) LN_f: the centred-gap identity `cgap_t = r_t·D/σx + m_t(σy/σx − 1)`, `|σx − σy| ≤ ‖PD‖/√d`, and the second-order remainder rho2;
  - (d) op-norm from an exact rational LDLᵀ Gram certificate (no sqrt in the kernel);
  - (e) the score-gap decomposition (rank-16 part plus tails) and the leak bound;
  - (f) glue: a real-valued E with enclosure hypotheses ⇒ FCStmt-shape soundness for M′₂ (FC-T5 shape; M′₂ logits added to FCDefs as a new def).
- **Rational E for FC-T1-s:** a computable Lean interval evaluator of dsl.py (FC6/FC7), with per-op soundness lemmas in the L2BBox style.
- **Lemma (f, part 3):** `fc5_point` (FC/Tail.lean) is the pointwise assembly. Its remaining hypotheses (hW, hL, hD, hm, hsy) are about attention-difference sums, discharged by `attn_lin_upper`, `vec_sum_le`, `lp_dual_le`, `ratio_le_vertex` and `box_*`. FC5 status: the generic lemmas are complete. Composing them into `fc_sound` for the Lean evaluator E happens in FC6, step by step against dsl.py.
- **Lemma (f, part 2):** `cgap_readout`, `fc5_reduce` (FC/Glue.lean) are the exact reduction of the FC-T5 gap for netLogits vs mech2Logits. What remains for the FC5 instances: FC6 (a Lean evaluator of dsl.py bounding the right side, plus kernel tables).
- **Lemma (f, part 1):** `core_identity` (FC/Core.lean) is the exact identity behind dsl.py's G_t. It compiles with no sorry.
- **Lemma (e):** `bilin_split`, `bilin_tail_le`, `ln0_diff_nrm`, `csm_add_row` (FC/Score.lean) compile with no sorry.
- **Lemma (d):** `opnorm_of_cert` (FC/OpNorm.lean) compiles with no sorry. FC6 must supply dyadic L (an approximate Cholesky of c²I − AᵀA − τI) and M = residual + τI, checked exactly.
- **Lemma (c):** `ln0_sub`, `sig_sub_abs`, `sig_sub_eq` (FC/LNf.lean) compile with no sorry. The exact remainder gives `rho2` with factor 1; dsl.py uses 2, which is looser and still sound.
- **Lemma (b):** `box_upper`, `box_lower`, `exp_box` (FC/Box.lean) compile with no sorry.
- **Lemma (a):** `FiveAxioms.FC.lp_dual_le` and `ratio_le_vertex` compile with no sorry. Blueprint FC5.lp / FC5.vertex.

## FC-A3 / FC-A4 (2026-12-24, stream 8 only)
- **Bit check:** not equal (max 8.2e-16).
- **Rebuilt twin (Vp rule):** 64 contexts per seed rational, 0 violations, coverage identical. 20k documents per seed float: 0 violations, coverage 0.891574 / 0.896159 (identical).
- **Sizes:** mechanism 2.06 Mbit (weights 1.95 + projection 0.11 + rule 0.002); certificate 18.46 Mbit; proof cost vs brute force 10^50.0 (I* = 56).
- **Rank Pareto:** r = 4 / 8 / 16 coverage at I* = 56 is 0.000 / 0.004 / 0.892 (s0).
- **Lean:** M′₂ (`qM2`, `sM2`, `hM2`, `mech2Logits`) and `FC5Stmt` / `FC5MarginStmt` added to FCDefs (build OK). Review sheet written. FC-A4 is PENDING-HUMAN.
- **FC6 (2026-12-24):**
  - Design memo `explain/FC6_DESIGN.md`. Finding: the frozen radii (about 7e-14) need P = 64 boxes.
  - Kernel pilot: H_al, chunked packed literals, 2.9 GB, about 12 ms per entry.
  - `FC/TabChk.lean`: row checker with `chkRow_sound`, `chkRange_sound` and `chkRow_real` (real-valued semantics). No sorry.
  - Next: link the packed data to θ_s (decide equality to the weight lists), then generate the H tables for all six frames per seed.
- **FC6 H and V tables certified (2026-12-24, seeds 0 and 1):**
  - All 12 table families have kernel-checked entrywise theorems against θ_s: `FC/T{s}/HTab.lean` `H_f_sound` and `FC/T{s}/VTab.lean` `V_f_sound` (V against `L2W.v1`, LN1 σ bracketed by squaring).
  - Cost: 138 modules, about 53 CPU-min, peak 3.73 GB. Axioms: only the three standard ones.
  - New generic files: `HSem`, `VChk`, `VSem`, `VRow`, plus `Iv` (interval sub, recip and sqrt with soundness). No sorry.
  - Generators `analysis/fc6_{h,v}tab.py` require `FC_IV_LONG=1`, the frozen run condition, and assert the frozen radius fingerprint.
  - Next: the atom tables (sR, nPR, nRa, psi1, nv1, nEt2), Gram certificates, E_s.
- **FC6 R-atom tables certified (2026-12-24, seeds 0 and 1):**
  - `FC/T{s}/RTab.lean` `R_sound a b j`: sR, nPR and the 16 nRa columns for all 4032 atoms, against `R1 = e0(b,j) + v1(a,j−1)` of θ_s.
  - Generic: `RChk` (integer checks), `RSem` (`rcore_sound`: triangle bracket, σ by squaring, four corner checks), `RRow` (`rrow_sound`, `zipAll_chunk`). No sorry.
  - Cost: 164 modules, 103 CPU-min, peak 4.57 GB. Generator `analysis/fc6_rtab.py` (exact Python mirror of every check).

- **FC6 lake-log fix (2026-12-24):** gate build OOM (12.3 GB lake, 28 GB log) traced to lake 4.37 re-printing Defs.lean's module-system warnings once per weighted import path (DECISIONS "FC6 imports and lake logs"). Generic modules use minimal imports; the E-chain modules are merged into `FC/EInst.lean`; certificate trees live outside the default target (`analysis/fc6_certs.sh`). LITE gates pass with the new root: G6 432 theorems, G9 126 declarations.
  - Commits are split by task. The gates ran once, on the full working tree. Each commit's root imports only modules that commit contains, so it is a closure-closed subset of the verified tree.
  - R and P theorem axioms (`lake env lean`): `T{0,1}.R_sound` and `T{0,1}.P_sound` use only propext, Classical.choice, Quot.sound.
- **FC6 ψ1 and nv1 tables certified (2026-12-24, seeds 0 and 1):** `FC/T{s}/PTab.lean` `P_sound x j` (504 atoms). Generic: `PChk`, `PSem` (`tri_sound`, `psi_sound`, `prow_sound`). Generator `analysis/fc6_ptab.py`. No sorry; axioms standard (checked with `lake env lean`).
- **FC6 Gram certificates (2026-12-24, seeds 0 and 1):** `FC/T{s}/GTab.lean`: `gramA`, `gramV`, `gram1` (tail matrices of FC-DEF-E against θ_s) and `gramQV`, `gramQ1` (stored factors), each `‖X v‖ ≤ c‖v‖`.
  - Generic: `GChk` (`chkGramRow`, integer diagonal dominance of `c²I − XᵀX − LLᵀ`), `GSem` (`gram_sound`), `GAlg` (`certA`, `certMV`, `certQ`: θ form), `MatL`. No sorry.
  - Cost: 23 modules per seed, about 45 CPU-min, peak 3.7 GB. Generator `analysis/fc6_gram.py`. Axioms standard (`analysis/fc6_certs.sh`).
  - Gates: LITE run on this commit's tree (root = previous root + GChk, GAlg, GSem, MatL).
- **FC6 nEt2 table certified (2026-12-24, seeds 0 and 1):** `FC/T{s}/ETab.lean` `E_sound a b i`: `|nEt2(a,b,i) − ‖vEt θ_s V_s a b i‖| ≤ E_RE/2^78` for all 4032 atoms; `E_RE/2^78` equals the frozen radius exactly.
  - Generic: `EAlg` (`vEt_eq`, `Mr_alt`: double-centred LN2 grid times `Mr`), `EChk`, `ESem` (`vEt_near`, `e2_sound`, `etab_generic`). No sorry.
  - Two kernel passes (corner-checked `y = ln0(R1)·M~`, then exact sums); pass error 8.5e-22. Cost: 185 modules per seed, about 2.5 CPU-h, peak 4.9 GB. Generator `analysis/fc6_etab.py`. Axioms standard (`analysis/fc6_certs.sh`).
  - Gates: LITE run on this commit's tree.
- **FC5/FC6 E_s instances (2026-12-24, FC-A4 condition 1):**
  - Generic (`FC/EInst.lean`, default target): the frozen evaluator `Es`, the fallback `Bfb`, `Es_sound`, `Es_FC5`, `margin_of_bound`. Support: `EIv`, `EFwd`, `ESc`. No sorry.
  - Instances (`FC/T{s}/EInst.lean`, generated by `analysis/fc6_einst.py`): `D_s`, `hyp_s`, `E_s := Es 64 θ_s V_s 8 D_s`, `fc5_s{0,1} : ∀ imax, FC5Stmt θ_s V_s E_s imax`, `fc5m_s{0,1}` (margin form).
  - `bash analysis/fc6_certs.sh` (seeds 0 and 1): OK, all instance and table theorems use only propext, Classical.choice, Quot.sound (`results/explain/fc6-certs.txt`).
  - Pending human: protect and hash-pin `FC/EInst.lean` and `FC/T{s}/EInst.lean` (FC-A4 registration); lakefile `allowNonModules = true` (DECISIONS).
  - Python mirror `fiveax/fc/e_mirror.py` of `Es` (exact rationals; tests `tests/unit/test_fc_mirror.py`). Seed 0, stream 8, 4 documents, i = 1..30 (`analysis/fc7_mirror_run.py`, `results/explain/fc7-mirror-s0.json`): atomsOK and fwdOK true, no position falls back to `Bfb` (63.60); E_s min 5.4e-4, median 0.033, max 11.44 (doc 2, i = 28). Not cross-validated against Lean (FC7).
  - Gates: LITE run on this commit's tree.
- **FC7 design and Kronecker lemmas (2026-12-25):**
  - Gating: FC_PREREG §5 picks the 64 audit contexts with the DECISION seed h_1, and a look is consumed when any sample is drawn. The audit waits for the human. Development uses stream 8 only.
  - Kernel pilots (one 64×64 stage `vmI u θ0.Wq`): ℚ definitions 12 s; integer Finset form 1.6 s; Nat loops 2.1 s; Kronecker (4 GMP multiplications) 0.058 s. The kernel costs about 15–25 µs per step, so dots must be single multiplications.
  - `FC/Kron.lean`: `kron` (digit `n−1` of `A·R` is the dot product when `n²·max a·max m < B`), `digits_sum`, `kdot` (packed literals). `FC/KDy.lean`: `dotQ_dy` (dyadic weights to integers). No sorry.
  - Design memo `explain/FC7_DESIGN.md`: interval×interval dots via canonical ± parts (`clo = a⁺c⁺ − b⁺c⁻ − a⁻d⁺ + b⁻d⁻`, valid unless both straddle 0; precondition is itself one dot).
  - Gates: LITE run on this commit's tree.
- **FC7 packed vectors and stage check (2026-12-25):** `FC/KVec.lean`: `dotQ_kron`, `clo_split`/`chi_split` (sign-split formula, brute-force checked first), `dotI_kron`, Bool checkers `pbB`, `canB`, `chkVm` with `chkVm_sound`. No sorry.
  - Pilot `analysis/fc7_pilot_stage.py` (seed 0, atom (0,0), `vmI u θ0.Wq`): proved in the kernel with standard axioms; stage check 0.22 s (vs 12 s in ℚ), weight checks 0.77 s + 6.1 s once per matrix.
  - Gates: LITE run on this commit's tree.

### FC7 (cont.) — per-position staging (2026-12-25)
- Plan: measure Epos per-position kernel cost with literal F/C/D; if too costly, stage mkPQ field by field.
- One-piece `decide +kernel` on Epos: i=3 21 s / 6.1 GB; i=28 killed at 10 GB (RSS watchdog).
- Added lean/FiveAxioms/FC/KPQ.lean: pq_* unfolding lemmas for the 20 mkPQ fields, PQ.ext', Epos_m.
- analysis/fc7_pilot_pos.py (stream 8, doc 0, seed 0): positions 3 and 28 proved, 66 s type checking, 6.5 GB peak;
  `#print axioms` = propext, Classical.choice, Quot.sound; values = mirror.
- Remaining: literal Fl/Cl/Dl stage certificates, atomsOK/fwdOK, Es assembly (FC7_DESIGN §8).
- FC7 stage (c): analysis/fc7_dlit.py → lean/FiveAxioms/FC/T0/DLit.lean; `DL_eq : DL = D0` (psi, nv1, cq, cr literal).
  One all-rows decision killed at 10 GB; split per row: compile 419 s, 5 GB. analysis/fc7_certs.sh 0 → OK (standard axioms).
  Added generic lean/FiveAxioms/FC/KLit.lean (KB, Q4, iq, g1, g2, z1, z2).

### FC7 (cont.) — atom stage and per-context stage (2026-12-25)
- Generic modules (default target, no sorry): `FC/KAt.lean` (Kronecker `vmI_kron'`, `chkW`, atom unfolding `at_*`,
  `fwd_congr`, `fwdOK_congr`), `FC/KPack.lean` (in-kernel packing `pk4`, `ivP_pk4`, `vmK_eq`, `chkW_sound`),
  `FC/KChain.lean` (chains `q1K` … `qMK`, `q1_eq` … `qM_eq`, `qtok_of`, `qpos_of`, `atomsOK_of`, fast columns
  `trZ`/`colsP` with `KM.ofCheck`), `FC/KFwd.lean` (`fw_*`, `mc_*`, `Fwd.ext'`, `ECtx.ext'`, `Es_of`, `KW2`).
- Seed-0 atom stage (`analysis/fc7_atoms.py`, `analysis/fc7_certs.sh 0`): KW 58 s; L0–7 8 × 14 s; Q0–62 about 150 s each
  (2 parallel, 6 GB); Agg split into AggQ, AggS0–3 (about 160 s each), Agg (134 s; one module with all sums was killed
  for memory). `t_qtok`, `t_qpos`, `t_atomsOK`, `DL_eq`: only propext, Classical.choice, Quot.sound.
- Literal D tables (`analysis/fc7_dtab.py`): twelve column tables 22–43 s each; atom tables nPR, sR, nEt about 360 s
  each; nRa split per `a` (a 3 MB literal elaborates at 6.3 GB; per-`a` modules 53–125 s, up to 6.2 GB because `tQ`
  lookups walk long lists). `DT_eq : DT = D0`: standard axioms.
- Per-context stage (`analysis/fc7_ctx.py`, `analysis/fc7_ctx.sh`), stream 8 doc 0: literal modules of at most 600 KB
  (each about 20 s, 3.8 GB); atoms part (126 chain rows) 20 min in one module. Forward rows profiled: s1, sm, h1, y
  rows about 9 s each, V2 4 s, kx 2.5 s, the rest under 0.5 s: about 44 s per position, about 46 CPU-min per context.
  Each part is split into definitions, 4 row modules (parallel) and a combining module.
- Fixes: `maxRecDepth` for large literals; `u2` noncomputable; typed binders in generated statements.
- Context s8d0 complete: `E1` … `E30` (`FC/T0/C/Xs8d0.lean`), standard axioms; exact agreement with
  `results/explain/fc7-mirror-s0.json` at all 30 positions. Fixes along the way: `FC.KPQ` import in position chunks
  (unknown names had been auto-bound), position chunks of 10 exceeded 4.5 GB (now 3 per chunk), newline-separated imports.

### FC7 — seed-generic generators (2026-12-25)
- fiveax/fc/e_mirror.py: `load_theta(s)`, `load_D(s, th)`, `w_scales(s)`, `a8_scales(s)` (seed-0 originals kept;
  tests/unit/test_fc_mirror_seeds.py checks agreement at seed 0 and the seed-1 scales).
- analysis/fc7_{dlit,atoms,dtab,ctx}.py take the seed (`FC7_SEED`, DLit by argument); names and column scales are read
  from the seed's W/A8/EInst files. Seed-0 output checked byte-identical (KW, KW2, L3, Q5, Agg, DLit, DT, D_hal, D_nRa_3).
- fc7_ctx.sh / fc7_certs.sh pass the seed; seed-s>0 context results go to results/explain/fc7-ctx/t<s>-<tag>.*.
- Seed-1 mirror (stream 8 doc 0): atomsOK, fwdOK, all 30 Epos present. Seed-1 atom certificates: building.

### FC7 — per-context cost reduction (2026-12-25)
- FC/KDotP.lean (`vOK`, `vOKr`, `ir`, `dotP`, `dotP_eq`, `dotP_eq0`): packed literal vectors with straddle masks;
  `dotI = dotP` for checked vectors with disjoint masks. FC/KDot.lean (in-kernel packing, superseded) dropped unused.
- FC/KQM.lean (`qM_eqL`, `okL`, `z4`): qM from the seed stage's okR and Q2 literal. FC/KCtxP.lean (`h1proj_P`).
- analysis/fc7_atoms.py `--only V` (stage V: A.V<k>, A.VAgg.hV, packed q1/k1/v1 of all tokens and positions);
  analysis/fc7_certs.sh `FC7_ONLY_V=1`; analysis/fc7_pack.py (shared packing helpers).
- analysis/fc7_ctx.py: packed forward rows, seed-table atoms, packed context data.
- Results: s8d1 (intermediate generator: packed forward only) 78 CPU-min; s8d2 (final) 38 CPU-min; both E1 … E30 with
  standard axioms only (results/explain/fc7-ctx/s8d{1,2}*). s8d0 (list literals, about 120 CPU-min) stays as committed.
- Checks: q1, qM, a1, am never straddle 0 on stream-8 docs 0–7, seeds 0 and 1 (generator asserts it per context).

### FC4 — layer-2 mass accounting (2026-12-25) — DONE
- Plan: declare the five categories (DECISIONS), compute the network's float64 layer-2 attention on stream 8 docs
  0 … 9,999 for seeds 0 and 1, partition each row by key category, check the row sums, report by position class and
  N_c regime.
- Result: max |row sum − 1| = 6.7e-16 (620,000 rows per seed; acceptance 1e-12). Clean 1–30 (s0): sink 0.189,
  matched 0.414, leak 0.016, partial 0.064, other 0.317. Clean 1–56 (s0): 0.129 / 0.537 / 0.020 / 0.051 / 0.263.
  Late (s0): 0.043 / 0.713 / 0.027 / 0.040 / 0.177. Seed 1 within 0.02 of seed 0 in every class.
  N_c = 0 rows (clean 1–56): sink 0.35, other 0.60 (no matched or leak key exists); N_c ≥ 2: matched 0.66.
- Commands: `PYTHONPATH=. .venv/bin/python analysis/fc4_mass.py {0,1} 10000`.

### 2026-12-25 — author decisions applied; CX3 prepared
- HA-008 option A, HA-005, HA-006 applied under explicit author authorisation (commit 62aca7d): EDef split, 49 files
  pinned (manifest 318 files), `allowNonModules = true` after a scratch test (gate log 46.5M → 2.0M lines).
- HA-009 (publication): GitHub rejects the history (235 MB log in 81b905a, before FC0); route via a release asset.
- HA-010 (free compute): public CI repo + GitHub Actions (4 vCPU / 16 GB runners, free for public repos).
- CX3: K56 modules + Main56 generated; N = 32 test of the same generator proved `a0_l2b_32` locally (19 modules,
  ~2 CPU-h, peaks 4.7–6.5 GB). Commands: `python3 analysis/x_l2b_kmods56.py [N]`; build via `lake build FiveAxioms.L2B.K32.<m>`.

## 2026-12-25: CX3 result: a0_l2b_56 CI-checked (I* = 56)
- l2b56-kernel run #1 on five-axioms-ci: 20 shards passed in 1h11m–1h43m each; assemble passed.
- 580 kernel modules plus 17 A8 modules, 15,017 kernel theorems, 39.4 CPU-h, peak 6.2 GB.
- Axioms are the standard three only, and the source hashes match the local tree.
- Recorded in AMENDMENTS FC-ISTAR-1 (I* = 56). Evidence is in results/explain/ci/l2b56-run1/. A gold rebuild on a trusted machine is still pending.

## 2026-12-25: FC7 look-1 preparation (Step 1 of the author's GO; no draw)
- Added analysis/fc_look.py, the DECISION script (FC_PREREG §5), with 7 unit tests on a fake FC0.
- Added the FC7 generator fallback branch (Es_of_none) and the per-token t_max split (peak 14 GB → 7.1 GB).
- Added the CI workflow fc7-audit (diag / look1).
- Local checks:
  - stream-8 doc 3, seed 0, at I* = 56: E1 … E56 with standard axioms (2529 s wall-clock, 2 jobs);
  - doc 18 at imax 30: the fallback at position 24 is proved `= Bfb`, standard axioms;
  - the summary parser reads both correctly.
- The pre-draw readings are in AMENDMENTS FC-LOOK1-PLAN. The 345 pinned files are unchanged since d5d67bf.

## 2026-12-26: DECISION look 1 (seeds 0, 1): infrastructure failure and identical rerun
- **Attempt 1:** started 04:50:04Z (ledger istar and draw entries). It was killed at about 06:43Z by the agent session's 2-hour
  limit on background processes. This was the harness, not the code.
  - At the time, seed 0 was complete: the log printed coverage 0.9035, CP lower 0.8964, 0 violations, fallback 0.0087. No
    result file was written, because it is written at the end.
  - Seed 1 had been drawn (sample sha256 b4a6e1c5…, ledger entry before any E) and evaluated to 4000 of 10000 pairs.
  - The log is kept at scratchpad/look1-attempt1-killed.log and will be copied to results/ with the verdict.
- **Attempt 2:** identical code on identical samples (ledger "rerun" entries, sample hashes checked), run detached from the
  session (setsid nohup). Started about 06:53Z.
- fc7-audit diag run: id 51899173393 (five-axioms-ci, commit fec0550), dispatched by the author 2026-12-26 about 04:51Z.

## 2026-12-26: DECISION look 1, seeds 0 and 1: verdict GO
- **Run:** the identical-code rerun (commit 50bbd7e, samples identical to the ledger draws) finished at 09:37Z and wrote results/fc-look1-s01.json.
- **Logs:**
  - results/fc-look1-s01-run1-killed.log (attempt 1, killed by the harness);
  - results/fc-look1-s01-run2.log.
- **Per seed (I* = 56, α1 = 0.01, n = 10,000, threshold 1/2):**

  | Seed | Coverage | CP lower | Violations | Fallback | min(E − err) |
  |---|---|---|---|---|---|
  | 0 | 0.9035 (9035/10000) | 0.8964 | 0 (0 at tol 1e-9) | 0.0087 (87) | 5.2e-4 |
  | 1 | 0.9123 (9123/10000) | 0.9055 | 0 (0 at tol 1e-9) | 0.0068 (68) | 9.3e-4 |

- **GO** (CP lower > 0.80 on both design seeds). No violation, so the author's integrity rule is not triggered.

## 2026-12-26: seeds 2–4 confirmation: blocked before any E (missing input, not a code fault)
- **Started:** `fc_look.py --look 1 --seeds 2 3 4 --jobs 4` at 09:37:56Z, from commit 50bbd7e.
- **Seed 2 draw:** appended to the ledger before any E, with sample sha256 57c1e7aa9a3d8f4a9a4063b0263174280ae57790bfd71a31da4f73c3dcaa8299.
- **Failure:** `e_mirror.load_theta(2)` then raised FileNotFoundError, because lean/FiveAxioms/FC/W2.lean does not exist. FC6 exported exact weights W_s only for the design seeds 0 and 1 (commit 158822b). W3 and W4 are missing too.
- **What this did not reach:** no E was computed for any confirmation seed. The seed 3 and 4 samples were not drawn.
- **Required input:** W2–W4, which would come from the committed analysis/fc6_weights.py SEED, using the A8 S2–S4 data, which exist.
- **What it touches:**
  - **Unchanged:** no pinned file, E, dsl.py or e_mirror.py.
  - **Added:** new mirror inputs.
- **Status:** stopped and reported to the author. Their approval and an AMENDMENTS entry are needed before generating W2–W4 and resuming. Seed 2 will reuse its drawn sample, logged as a rerun.

## 2026-12-26: FC-CONF-PREP step 2 (regression): stopped on a header-only difference
- **Change under test:** analysis/fc6_htab.py, 2 lines (SX read from the seed's A8 data; FROZEN_MAXR read from the seed's FC3 file). Uncommitted.
- **Where it ran:** a scratch git worktree of HEAD d841365 with the changed script. No pinned file in the main tree was touched.
- **htab, seeds 0 and 1:**
  - The changed script and the original HEAD script produce identical output (`diff -r` of T0/ and T1/, and of fc6-htab-s{0,1}.json). So the change is a no-op for the design seeds.
  - Both differ from the committed T0/T1 H files: 74 files, all in `import` lines only. Every non-import line is identical.
  - Cause: the H and V files were committed at e7097cb, before analysis/flat_imports.py was introduced at 7c46241. Since then the generators emit flattened import headers ("same environment"; DECISIONS "FC6 imports and lake logs": "The table generators keep their current headers"). The committed H and V files were never regenerated.
- **All generators, seed 0** (htab, vtab, rtab, ptab, gram, etab, einst; about 2 min in total, peak 0.7 GB):
  - 69 changed files, all H/V tables plus VTab and VFrames, all differing in import lines only;
  - R, P, G and E tables, EDef and EInst: byte-identical;
  - JSON metadata: identical.
- **fc3_dsl.py seed 0 (FC_ER_RANK=16, 64 contexts):** identical to the committed fc3-dsl-s0-r16.json except the wall-clock field `seconds` (86.25 vs 83.88).
- **Status:** stopped, per the author's rule "if anything differs, stop and report". Reported.

## 2026-12-26: fc7-audit diag run 51899173393: FAILED (infrastructure / CI), read-only record
- **Failed jobs:** fc6 (0) after 5 h 44 m and fc6 (1) after 5 h 35 m. Then assemble failed (13 s). fc7 and ctx were skipped. The author forwarded GitHub's e-mail; each failed job carries 2 annotations, not yet seen.
- **Results branch:** ci/fc7-diag-results-51899173393 at c16629a (source fec0550). fc7-audit-summary.json reports ALL_OK false, with no context outputs.
  - Its stages/fc6-certs-s{0,1}.txt are the committed results/explain/fc6-certs.txt (dated 2026-12-25), copied by the Pack step because the run produced none. They are not evidence from this run.
- **Likely cause, to be confirmed from the annotations:** the 350-minute job limit, or a resource kill.
  - The fc6 stage compiles the seed's whole FC6 tree: 368 modules in 8 levels. Level 6 alone has 202 modules (126 E tables).
  - It compiles at most 2 at a time, on one runner.
  - Locally this costs about 5 CPU-h per seed.
- **Status:** no fix applied. A CI-only split was proposed to the author; it needs the author's OK before any look1 dispatch.

## 2026-12-26: FC-CONF-PREP and FC-CI-SPLIT (details in AMENDMENTS)
**FC-CONF-PREP**
- fc6_htab.py is de-seeded (2 lines). New driver fc_noflat.py applies the committed import layout.
- Regression on seeds 0 and 1: byte-identical with the layout procedure. Run directly, differences are in import lines only.
- FC3 for seeds 2–4: all within caps.
- T2 built: 378 files, headers equal to T1.
- **T3 and T4 not buildable:** the fc6_htab exactness check fails on H_Fr (seed 3: 1 entry, ratio 1.004; seed 4: 11 entries, ratio 1.875).
  - Cause: in dsl_tables.frames the readout direction r is not enclosed.
  - Stopped and reported. No seed 2–4 E has been computed.
- Hashes are recorded in AMENDMENTS and the ledger.

**FC-CI-SPLIT**
- Plan/wave workflow, evidence-only summary, audit and wave stages.
- Tested locally: plan, audit (seed 1: 541 modules, standard axioms), summary on partial evidence, one wave shard.
- FC7 local costs measured on seed 1 under load: DLit 487 s, KW 73 s, L3 18 s, Q30 145 s, Q61 138 s, AggQ 8 s, AggS0 178 s, Agg 162 s, V30 81 s, VAgg 3 s, D_hal 44 s, D_nPR 321 s.
- **2026-12-26:** the author pushed the FC-CI-SPLIT bundle (five-axioms-ci main 2cd1273, from main-repo caa461e) and dispatched fc7-audit in mode diag. I am monitoring it read-only through the results branch.
- **2026-12-26, diag run 51941684243 failed: nothing compiled.**
  - The plan job spent its 120-minute limit in the generic `lake build` and never uploaded the `plan` artifact, so both wave-0 jobs failed at download.
  - **FC-CI-SPLIT-2 (CI tooling only, in AMENDMENTS):** the generic modules now run as planned `lean -o` waves. The waves are gated on the plan job succeeding, and the uploads fail when a file is missing.
  - Local imitation of the job chain (generic waves 0–2 and seed 0 wave 3, each a fresh tree that installs only earlier shard tarballs): every module exited 0.
- **2026-12-26:** the author pushed the FC-CI-SPLIT-2 bundle (five-axioms-ci 3e2a109, from 6de0d61) and dispatched fc7-audit in mode diag. I am watching for the results branch.

## 2026-12-26: FC-AMEND-FR steps 1–3 done (details in AMENDMENTS)
- **Fix:** r is enclosed in dsl_tables.frames (2 lines).
- **Widening:** only H_Fr/V_Fr change, and both radii grow. Float E: new ≥ old on 17,792 diagnostic pairs. Exact E: new ≥ old on 3,000 pairs (seeds 0–2). Coverage is unchanged.
- **Self-check:** passes on all 5 seeds. H_Fr ≤ 0.003 of its radius; the worst table on any seed is 0.039.
- **Built and hashed before any E:** T2 (6 files changed), T3 and T4 (new). Manifest is in AMENDMENTS and the ledger.
- **T0/T1:** 8 pinned files are regenerated in scratch and await the author's re-pin.
- **Not done:** seeds 3 and 4 not drawn; no seed 2–4 E computed.
- **Diag run 51985781989:** failed on an elan download flake (`lake: command not found`). Fixed in FC-CI-SPLIT-3.

## 2026-12-27: FC-AMEND-FR steps 4–5 complete (DECISION stream; details in AMENDMENTS)
- **Re-pin and patch:** FC-PIN-3 re-pin applied (345 files), plus `fc_look --reeval`.
- **Step 4:** look 1 re-evaluated on the same samples. GO under both readings. Coverage and CP bound are unchanged. Exact E: new ≥ old on all 20,000 pairs.
- **Step 5:** seeds 2, 3 and 4 have CP lower bounds 0.934, 0.865 and 0.941, all with 0 violations. 0 of 3 fail, so no B4 under the amended reading. The strict reading gives B4.
- **CI:** diag #5 is green, so seeds 0 and 1 are CI-checked. Conf #4 evidence passed, with its final jobs red from the Audit-files packaging bug.
- **Next:** FC-CI-SPLIT-4 fix, then a clean conf re-run. look1 (prep 52008167536) is running.
- **Infrastructure:** step 5 needed 3 attempts because of container restarts. All attempts used identical code and samples, and are logged.
