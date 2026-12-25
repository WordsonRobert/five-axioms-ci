# Tasks (machine-parsed by tools/next_task.py)
Status: TODO, DONE, BLOCKED(human|gpu|prereg|network|proof|amendment)

## B0 | status: DONE | prio: 0 | deps: - | kind: infra | frozen: no
accept: make doctor green
attempts: 0

## B1 | status: DONE | prio: 0 | deps: B0 | kind: infra | frozen: no
accept: human signs off every statement in Challenge.lean and Defs.lean, then runs `make freeze`
attempts: 0

## B2 | status: DONE | prio: 0 | deps: B0 | kind: infra | frozen: no
accept: tests/locked passes; hashes recorded at the same `make freeze` as B1
attempts: 0

## B3 | status: BLOCKED(human) | prio: 0 | deps: B0 | kind: infra | frozen: no
accept: PLAN, GRID, MARGINS drafted as PROPOSED; author approves or edits; tag plan-frozen
attempts: 0

## L1 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: no
stmt: FiveAxioms.softmax_pos, FiveAxioms.sum_softmax, FiveAxioms.softmax_add_const   accept: in FiveAxioms, sorry-free
attempts: 0

## L2 | status: DONE | prio: 1 | deps: L1 | kind: lean | frozen: no
stmt: FiveAxioms.lse_add_const, FiveAxioms.le_lse, FiveAxioms.lse_le_max_add_log   accept: in FiveAxioms, sorry-free
attempts: 0

## L3 | status: DONE | prio: 1 | deps: L1,L2 | kind: lean | frozen: no
stmt: FiveAxioms.hasFDerivAt_lse   accept: in FiveAxioms, sorry-free
attempts: 0

## L4 | status: DONE | prio: 1 | deps: L2 | kind: lean | frozen: no
stmt: FiveAxioms.convexOn_lse   accept: in FiveAxioms, sorry-free
attempts: 0

## L5 | status: DONE | prio: 1 | deps: L3,L4 | kind: lean | frozen: no
stmt: FiveAxioms.convexOn_ce, FiveAxioms.hasGradientAt_ce   accept: in FiveAxioms, sorry-free
attempts: 0

## L6 | status: DONE | prio: 1 | deps: L5 | kind: lean | frozen: no
stmt: FiveAxioms.strongConvexOn_obj   accept: in FiveAxioms, sorry-free
attempts: 0

## L7 | status: DONE | prio: 1 | deps: L6 | kind: lean | frozen: no
stmt: FiveAxioms.dist_minimizer_le, FiveAxioms.strongConvex_gradient_mono   accept: in FiveAxioms, sorry-free
attempts: 0

## L8 | status: DONE | prio: 1 | deps: L6,L7 | kind: lean | frozen: no
stmt: FiveAxioms.existsUnique_isMinOn_obj   accept: in FiveAxioms, sorry-free
attempts: 0

## L9 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: no
stmt: FiveAxioms.sum_logits_sq_le, FiveAxioms.abs_logits_le   accept: in FiveAxioms, sorry-free
attempts: 0

## L10 | status: DONE | prio: 1 | deps: L1 | kind: lean | frozen: no
stmt: FiveAxioms.softmax_l1_lipschitz   accept: in FiveAxioms, sorry-free
attempts: 0

## L12 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: no
stmt: FiveAxioms.sherman_morrison_sub   accept: in FiveAxioms, sorry-free
attempts: 0

## L11 | status: DONE | prio: 2 | deps: L3 | kind: lean | frozen: no
accept: explicit L with ‖∇²lse z - ∇²lse z'‖ ≤ L‖z - z'‖
attempts: 0

## T1.1 | status: DONE | prio: 1 | deps: L8 | kind: lean | frozen: yes
stmt: Frozen.plateau_unique   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T1.2 | status: DONE | prio: 1 | deps: L5,L7 | kind: lean | frozen: yes
stmt: Frozen.moment_projection   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T1.5 | status: DONE | prio: 1 | deps: T1.2 | kind: lean | frozen: yes
stmt: Frozen.mlp_log_feature, Frozen.mlp_prob_feature_fails   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T2.1 | status: DONE | prio: 1 | deps: L5 | kind: lean | frozen: yes
stmt: Frozen.representer_any_iterate   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T2.2 | status: DONE | prio: 1 | deps: T2.1,L9 | kind: lean | frozen: yes
stmt: Frozen.logit_decomposition   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T2.3 | status: DONE | prio: 1 | deps: L7 | kind: lean | frozen: yes
stmt: Frozen.iterate_certificate   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T2.4 | status: DONE | prio: 1 | deps: L7 | kind: lean | frozen: yes
stmt: Frozen.certified_removal_mean, Frozen.certified_removal_masked   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T2.6 | status: DONE | prio: 1 | deps: L12 | kind: lean | frozen: yes
stmt: Frozen.exact_loo_ridge   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T3.1 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: yes
stmt: Frozen.linear_escape_time   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T3.2 | status: DONE | prio: 1 | deps: T3.1 | kind: lean | frozen: yes
stmt: Frozen.perturbed_escape_bounds   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T3.3 | status: DONE | prio: 1 | deps: T3.1 | kind: lean | frozen: yes
stmt: Frozen.discrete_escape   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T3.4 | status: DONE | prio: 1 | deps: T3.2 | kind: lean | frozen: yes
stmt: Frozen.timing_ratio_limit   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T4.1 | status: DONE | prio: 1 | deps: T1.1 | kind: lean | frozen: yes
stmt: Frozen.icl_vs_memo_boundary   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T6.2 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: yes
stmt: Frozen.independence_A1, Frozen.independence_A2, Frozen.independence_A3, Frozen.independence_A4   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T7.1 | status: DONE | prio: 1 | deps: L10,T2.2 | kind: lean | frozen: yes
stmt: Frozen.breakdown_bound   accept: Comparator accepts (statement still needs B1 sign-off)
attempts: 0

## T1.2b | status: DONE | prio: 1 | deps: T1.2 | kind: lean | frozen: no
accept: lambda=0: uniqueness of the gauge-fixed minimiser under FeatureNondegenerate
attempts: 0

## T1.3 | status: DONE | prio: 2 | deps: T1.2b | kind: lean | frozen: no
accept: lambda -> 0 limit
attempts: 0

## T1.4 | status: DONE | prio: 2 | deps: T1.2 | kind: lean | frozen: no
accept: signed miscalibration; N* needs an exact definition
attempts: 0

## T2.5 | status: DONE | prio: 2 | deps: T2.4,L11 | kind: lean | frozen: no
accept: second-order interval, with the missing ‖φ‖ factor; generic core is FiveAxioms.influence_error
attempts: 0

## T4.2 | status: BLOCKED(spec) | prio: 3 | deps: T3.2,T4.1 | kind: lean | frozen: no
accept: stretch
attempts: 0

## T5.1 | status: DONE | prio: 1 | deps: L7,T2.4 | kind: lean | frozen: no
accept: needs a definition of selfInfl; explicit kappa > 0
attempts: 0

## T5.2 | status: DONE | prio: 2 | deps: T5.1 | kind: lean | frozen: no
accept: Zipf curve
attempts: 0

## T5.3 | status: DONE | prio: 2 | deps: T5.1 | kind: lean | frozen: no
accept: Feldman corollary
attempts: 0

## T6.1 | status: DONE | prio: 3 | deps: T1.1 | kind: lean | frozen: no
accept: simplified NDL model; same log-feature caveat as T1.5
attempts: 0

## T8 | status: DONE | prio: 3 | deps: L7 | kind: lean | frozen: no
accept: GD contraction (needs L-smoothness)
attempts: 0

## E0 | status: DONE | prio: 1 | deps: B0 | kind: python | frozen: no
accept: CPU only: bitwise equal. MUST be repeated on the GPU used for LOO
attempts: 0

## E1 | status: DONE | prio: 1 | deps: B0 | kind: python | frozen: no
accept: posterior predictive matches pstar to 1e-3
attempts: 0

## E2 | status: DONE | prio: 1 | deps: E0 | kind: python | frozen: no
accept: shape, causality, parameter count
attempts: 0

## E3 | status: DONE | prio: 1 | deps: E1,E2 | kind: python | frozen: no
accept: empty/unseen deletion is bitwise identical to base
attempts: 0

## E4 | status: DONE | prio: 1 | deps: E1 | kind: python | frozen: no
accept: gradient certificate <= 1e-8; closed-form check. Feature extraction Phi_k still depends on T1.5 amendment
attempts: 0

## E5 | status: DONE | prio: 1 | deps: E4 | kind: python | frozen: no
accept: matches ODE integration
attempts: 0

## E6 | status: DONE | prio: 1 | deps: E3,E4,B3 | kind: experiment | frozen: no
accept: done provisionally (lambda_eff 1e-4, alpha_eff 8 on 5 seeds); final once B3 approves the centre
attempts: 0

## E7 | status: BLOCKED(human) | prio: 1 | deps: E5,E6 | kind: experiment | frozen: no
accept: candidate predictions and MANIFEST staged; author approves B1+B3, then tag plan-frozen and prereg-v1 — agent part done 2026-12-22 (E-G: staging/prereg/predictions + MANIFEST). Remaining: author approves B1+B3, moves staging into prereg/, tags.
attempts: 0

## E8 | status: BLOCKED(gpu) | prio: 2 | deps: E7 | kind: experiment | frozen: no
accept: grid x >=10 seeds x 3 architectures
attempts: 0

## E9 | status: BLOCKED(prereg) | prio: 2 | deps: E8 | kind: experiment | frozen: no
accept: headline R + TOST
attempts: 0

## E10 | status: BLOCKED(prereg) | prio: 2 | deps: E7 | kind: experiment | frozen: no
accept: LOO >=200 docs x >=30 seeds; use certified_removal_masked
attempts: 0

## E11 | status: BLOCKED(prereg) | prio: 2 | deps: E10 | kind: experiment | frozen: no
accept: energy tests
attempts: 0

## E12 | status: BLOCKED(prereg) | prio: 2 | deps: E8 | kind: experiment | frozen: no
accept: phase timing
attempts: 0

## E13 | status: BLOCKED(prereg) | prio: 2 | deps: E8 | kind: experiment | frozen: no
accept: phase diagram
attempts: 0

## E14 | status: BLOCKED(prereg) | prio: 2 | deps: E10 | kind: experiment | frozen: no
accept: memorisation law
attempts: 0

## E15 | status: BLOCKED(prereg) | prio: 2 | deps: E8 | kind: experiment | frozen: no
accept: failure windows
attempts: 0

## E16 | status: BLOCKED(prereg) | prio: 2 | deps: E9 | kind: experiment | frozen: no
accept: mixed effects
attempts: 0

## E17 | status: BLOCKED(prereg) | prio: 2 | deps: E7 | kind: experiment | frozen: no
accept: Wurgaft et al. baseline
attempts: 0

## E18 | status: BLOCKED(prereg) | prio: 2 | deps: E9,E10,E12 | kind: experiment | frozen: no
accept: ladder
attempts: 0

## E19 | status: BLOCKED(prereg) | prio: 2 | deps: E8,E10 | kind: experiment | frozen: no
accept: 2% audit
attempts: 0

## P1 | status: DONE | prio: 2 | deps: - | kind: paper | frozen: no
accept: every citation fetched; arxiv.org is not reachable from the current container
attempts: 0

## P2 | status: DONE | prio: 3 | deps: E9 | kind: paper | frozen: no
accept: numbers.tex generated
attempts: 0

## P3 | status: DONE | prio: 3 | deps: P1,P2 | kind: paper | frozen: no
accept: sections
attempts: 0

## P4 | status: BLOCKED(prereg) | prio: 3 | deps: P3 | kind: paper | frozen: no
accept: builds
attempts: 0

## D0 | status: DONE | prio: 1 | deps: E6 | kind: experiment | frozen: no
accept: docs/D0_REPORT.md

## R3L | status: DONE | prio: 0 | deps: B0 | kind: lean | frozen: yes
accept: round-3 amendments (A3 accumulated gain, sharp T3.3, T1.5b, T3.5, A4EscapeShift, T4.1b) proved, Comparator accepts 27 statements

## EA | status: DONE | prio: 1 | deps: E6 | kind: experiment | frozen: no
accept: docs/R3_REPORT.md section 1 (S decomposition with CIs)

## EB | status: DONE | prio: 1 | deps: EA | kind: experiment | frozen: no
accept: V8/V9 declared before scoring; dev E reported; variant chosen; e_min rule applied (docs/R3_REPORT.md)

## T3.5c | status: DONE | prio: 1 | deps: R3L | kind: lean | frozen: no
accept: A3 consequences used by H5-H9 beyond T3.5 (greedy order for constant gains; reversal criterion)

## EC | status: DONE | prio: 1 | deps: EB | kind: experiment | frozen: no
accept: SGD arm on dev: plateau rule, gains, accumulated-gain timing predictions vs observed, labelled exploratory

## ED | status: DONE | prio: 1 | deps: EB | kind: experiment | frozen: no
accept: LOO pilot on dev, bitwise CRN check, masked certificate, H4 statistics end to end, tightness

## EE | status: DONE | prio: 2 | deps: EB | kind: experiment | frozen: no
accept: E17 Wurgaft et al. baseline from the paper (page/equation cited per choice), fit on calibration, scored on centre and dev

## EF | status: DONE | prio: 1 | deps: EB | kind: python | frozen: no
accept: every PLAN test implemented, golden values locked in tests, dry run on dev labelled DRY RUN

## EG | status: DONE | prio: 1 | deps: EB,EF | kind: experiment | frozen: no
accept: held-out predictions for the chosen variant + MANIFEST in staging/prereg (prereg/ is frozen); NO TAG

## EH | status: DONE | prio: 1 | deps: EG | kind: infra | frozen: no
accept: docs/GPU_RUNBOOK.md with commands, run counts, CPU s/step, GPU-hour estimates, E0 on GPU, guarded held-out command

## STM | status: DONE | prio: 1 | deps: R3L | kind: lean | frozen: no
accept: state/STATEMENTS.md: hypotheses of every statement and why each is needed

## BP | status: DONE | prio: 2 | deps: R3L | kind: lean | frozen: no
accept: every proved statement has \lean and \leanok; leanblueprint checkdecls passes

## XREG1 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: yes
stmt: FrozenX.softmax_logratio_le, FrozenX.kl_le_of_logit_close, FrozenX.l1_le_of_logit_close, FrozenX.attn_mass_bound, FrozenX.attn_mass_bound_set, FrozenX.expInterval_sound, FrozenX.class_lower_bound, FrozenX.logits_causal, FrozenX.invSqrt_enclose, FrozenX.ln0_perturb, FrozenX.nrm_mul_le, FrozenX.hellinger_transfer, FrozenX.matched_mass_closed_form, FrozenX.matched_mass_mono, FrozenX.iv_mem_add, FrozenX.iv_mem_mul, FrozenX.iv_mem_dot, FrozenX.l1_leak_sound, FrozenX.hellinger_transfer_avg, FrozenX.softmax_l1_osc, FrozenX.mix_dev, FrozenX.logit_ln_perturb, FrozenX.a0_layer1_leak, FrozenX.a0s1_layer1_leak, FrozenX.a0s2_layer1_leak, FrozenX.a0s3_layer1_leak, FrozenX.a0s4_layer1_leak  accept: proved in lean/FiveAxioms/{ExplainCheck,A8/Check,A8/S1..S4/Check}.lean, axioms propext/choice/Quot.sound; Comparator registration is AMENDMENT-REQUEST X-REG (docs/XREG_REVIEW.md, human)

## XREG2 | status: DONE | prio: 1 | deps: - | kind: lean | frozen: yes
stmt: FrozenX.a0_l2b_30  accept: lean/FiveAxioms/L2B/Check.lean builds after all 345 L2B/K modules pass; then add import FiveAxioms.L2B.Check to lean/SolutionX.lean

## FC0 | status: DONE | prio: 1 | deps: - | kind: infra | frozen: no
Pre-register Phase FC: explain/FC_PREREG.md, lean/FiveAxioms/FCDefs.lean (definitions and statement shapes), HUMAN_ACTIONS queue.

## CX1 | status: BLOCKED(human) | prio: 1 | deps: - | kind: infra | frozen: no
Rescoped by the author (no GitHub compute): private-VM gold tooling. Done: scripts/vm/gold.sh, ci/TOOLCHAIN.sha256 (= official v4.37.1 release, verified), docs/AZURE_RUNBOOK.md. Acceptance (a VM dry run returning gold.json) waits for HA-003.

## FC1 | status: DONE | prio: 1 | deps: FC0 | kind: experiment | frozen: no
Ceiling diagnostics on stream 8, seeds 0/1, all rungs: true-error CDF, in-cell adversarial sup, heterogeneity trees. B1 check.

## FC4 | status: DONE | prio: 2 | deps: FC0 | kind: experiment | frozen: no
Mass accounting of layer-2 attention (matched, leak, other) on stream 8; rows sum to 1 within 1e-12.
- 2026-12-25: `analysis/fc4_mass.py` (categories declared first: DECISIONS "FC4 mass-accounting categories"), seeds 0 and 1, stream 8 docs 0 … 9,999, positions 1 … 62: max |row sum − 1| = 6.7e-16 over 620,000 rows per seed. Clean 1–56 means (s0 / s1): sink 0.129 / 0.142, matched 0.537 / 0.536, leak 0.020 / 0.020, partial 0.051 / 0.051, other 0.263 / 0.252. `results/explain/fc4-mass-s{0,1}.json`.

## FC2 | status: DONE | prio: 1 | deps: FC1 | kind: experiment | frozen: no
Twin prototype of E (float + outward-rounded rational); 0 violations on >= 1e6 pairs per design seed; slack split; GO to Lean iff coverage >= 0.85.

## FC3 | status: DONE | prio: 1 | deps: FC2 | kind: experiment | frozen: no
Ladder Pareto (DL, coverage, mean E) for M and M′ rungs; freeze FC-DEF-E and the rung.

## FC5 | status: DONE | prio: 1 | deps: FC3 | kind: lean | frozen: no
Lean: generic symbolic fc_sound for FC-DEF-E (attention enclosure lemmas included).
- 2026-12-24: generic `Es_sound`, `Es_FC5`, `margin_of_bound` (FC/EInst.lean, in the default target). Per-seed instances `fc5_s0`, `fc5_s1`, `fc5m_s0`, `fc5m_s1` (FC/T{s}/EInst.lean, certificate tree checked by `analysis/fc6_certs.sh`; standard axioms). FC-A4 registration (protect and hash-pin `FC/EInst.lean` and `FC/T{s}/EInst.lean`) is PENDING-HUMAN.

## FC6 | status: DONE | prio: 1 | deps: FC3 | kind: lean | frozen: no
Lean: value / readout / LN sigma tables per seed, chunked decide +kernel.
- 2026-12-24: H and V tables certified, seeds 0 and 1 (HTab, VTab). Remaining: atom tables, Gram certificates, psi1, nv1, nEt2, E_s.
- 2026-12-24: R-atom tables (sR, nPR, nRa) certified, seeds 0 and 1 (RTab). Remaining: psi1, nv1, nEt2, Gram certificates, E_s.
- 2026-12-24: psi1 and nv1 tables certified, seeds 0 and 1 (PTab). Remaining: nEt2, Gram certificates, E_s.
- 2026-12-24: Gram certificates (five operator-norm bounds) certified, seeds 0 and 1 (GTab). Remaining: nEt2, E_s.
- 2026-12-24: nEt2 table certified, seeds 0 and 1 (ETab, all 4032 atoms, radius equal to the frozen one). Remaining: E_s instances.
- 2026-12-24: E_s inputs `D_s` and `hyp_s : EHyp 64 θ_s V_s D_s` from the certified tables, seeds 0 and 1 (FC/T{s}/EInst.lean). All tables done. The certificate trees are outside the default build target (lake log blowup, DECISIONS "FC6 imports and lake logs"), so `analysis/fc6_certs.sh`, not the gates, checks them; output `results/explain/fc6-certs.txt`.

## FC7 | status: TODO | prio: 1 | deps: FC5,FC6 | kind: lean | frozen: no
Kernel audit: 64 contexts per seed, Lean-evaluated E equals twin E exactly.
- 2026-12-24 probe: `decide +kernel` on `atomsOK (mkAtoms 64 θ0 V0 8)` (ℚ/Finset form of Es) used more than 12 GB in 78 s and was killed. FC7 needs an integer-only computable evaluator over packed lists (like the FC6 checkers), proved equal to `Es`, chunked per (context, position); the Python mirror is `fiveax/fc/e_mirror.py` (transliterated from the Lean definitions; not yet cross-validated against kernel evaluation).
- 2026-12-25: the audit contexts are drawn with the DECISION seed h_1 (FC_PREREG §5; drawing consumes look 1), so the audit itself waits for the human (FC8 gate). Machinery is built and validated on DIAGNOSTICS stream 8 only. Design `explain/FC7_DESIGN.md`: staged packed literals; Kronecker dots (one GMP multiplication per dot; 64×64 stage 0.058 s vs 12 s in ℚ). Generic lemmas `FC/Kron.lean` (`kron`, `digits_sum`, `kdot`), `FC/KDy.lean` (`dotQ_dy`).
- 2026-12-25: per-position stage: one-piece `Epos` decide is killed at 10 GB at i=28; staged by `FC/KPQ.lean` (field unfolding lemmas, `PQ.ext'`, `Epos_m`) and `analysis/fc7_pilot_pos.py`, positions 3 and 28 are proved in 66 s at 6.5 GB (standard axioms; equal to the mirror). F, C, D still enter as literals: stages (a)–(d) in FC7_DESIGN §8 remain.
- 2026-12-25: stage (c), seed 0: `FC/T0/DLit.lean` (`DL_eq : DL = D0`, literal psi/nv1/cq/cr; 419 s, 5 GB) by `analysis/fc7_dlit.py`; certificate script `analysis/fc7_certs.sh`. The mirror loads seed 0 only: seed-1 loaders still to generalize.

- 2026-12-25: atom stage (seed 0) and per-context stage done: `analysis/fc7_ctx.py`/`fc7_ctx.sh` prove `Es 64 θ0 V0 8 D0 c i = min (v/2^64) (Bfb θ0)` for a given context and positions 1 … I*. Validated on stream 8 doc 0, i = 1 … 30 (standard axioms, equal to the mirror). Remaining for FC7: seed-1 generators (seed-specific scales), cost reduction of forward rows, and the audit run itself (h_1 contexts: waits for the human).
- 2026-12-25: seed-generic generators (`FC7_SEED`); seed-1 atom stage proved (`results/explain/fc7-certs.txt`). Cost reduction (FC7_DESIGN §12): packed dots `FC/KDotP.lean`, seed-level layer-1 atoms (stage V, `A.VAgg.hV`), `qM_eqL` (`FC/KQM.lean`), packed context data (`FC/KCtxP.lean`). Stream 8 docs 1 and 2 proved (standard axioms); per context 38 CPU-min instead of about 120 (128 audit contexts: about 80 CPU-h). Remaining: the audit run itself (h_1 contexts: waits for the human).

## FC8 | status: TODO | prio: 1 | deps: FC7 | kind: experiment | frozen: no
DECISION looks (ledger), Clopper-Pearson, confirmation seeds 2-4; corollaries T3a-d, T4.

## FC9 | status: TODO | prio: 2 | deps: FC8 | kind: paper | frozen: no
FC_REPORT.md and paper sections from results/ only.

## CX2 | status: DONE | prio: 1 | deps: CX1 | kind: lean | frozen: no
Finish a0_l2b_30 (local run in progress; GitHub shards via HA); nanoda pilot; gold via HA.

## CX3 | status: TODO | prio: 2 | deps: CX2 | kind: lean | frozen: no
L2-B N = 56 under FC-A1 (<= 150 CPU-h external): generate modules, CI-check, gold.
- 2026-12-25: modules generated: `analysis/x_l2b_kmods56.py` → `L2B/K56/*` (235 modules, 9,700 kernel theorems) and `L2B/Main56.lean` (`a0_l2b_56`), reusing the proved N = 30 tree (DECISIONS "CX3 design"). Code path tested at N = 32 locally (`a0_l2b_32` proved, standard axioms; `results/explain/l2b-k32-test.txt`). CI workflow `.github/workflows/l2b56-kernel.yml` for the public CI repo (HA-010). Remaining: CI run (author pushes the CI repo and dispatches), then gold.
- 2026-12-25: CI-checked in five-axioms-ci run 51814981067: all 597 modules passed; a0_l2b_56 uses only the standard axioms; source hashes match (results/explain/ci/l2b56-run1). Acceptance needs a gold build on a trusted machine, so the status stays TODO.

## CX4 | status: TODO | prio: 3 | deps: CX2 | kind: infra | frozen: no
X-REG patches for A8 seed instances, a0_l2b_30, a0_l2b_56, FC-T1-s; queue HA.
- 2026-12-25: A8 seed instances and a0_l2b_30 already in WIP/SolutionX (HA-004). FC-T1-s proposal `docs/xreg/FC_T1_XREG.md`; HAs 005 (pin E_s files), 006 (allowNonModules), 008 (layout choice) queued. a0_l2b_56 waits for CX3.
