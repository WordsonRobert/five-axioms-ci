# STATUS — Locking In (2026-12-23)
**Outcome:** Tier 1 (all-contexts ε for the logits of a real trained model) is BLOCKED on every allowed target. Both A3 branches failed
(X2/X5/X6), and on A0 the adversarial ε is about the logit scale (X4). Per A3, the paper is the negative-result write-up: `paper/explain.pdf`.
**Proved (kernel, axioms propext/choice/Quot.sound only):** target-independent L1/L2/L3/L4a/L7-core/L10/L12/LN theorems, plus A8
`FiveAxioms.A8.a0_layer1_leak`, an all-8^63-contexts layer-1 previous-token bound for the A0 seed-0 checkpoint (1009 `decide +kernel` chunks).
**Empirical:** E_M 0.889–0.917 (5 seeds; success ≥ 0.80); E5 on seed 0 (seeds 1–4 replicating); the A8 table replicated by the integer twin on seeds 1–4.
**Report:** `explain/FINAL_REPORT.md`. Bundle: `explain/W2/`, `five-axioms.bundle`.
**Still pending (protected files, author):** Comparator/lakefile registration of the Explain statements (AMENDMENT-REQUEST).

# STATUS — round 4 FINAL (2026-12-22)
**Done:** every CPU task. Lean: 27 frozen (Comparator OK, both kernels) + 16 round-4 statements (kernel-checked); 169 theorems, axiom audit clean.
E-A…E-H done (E-C exploratory, E-D pilot, E-F dry run). P1–P3 done (paper builds). Full gates pass.
**Blocked:** T4.2 (spec); B3, E7 (author approval/tags); E9–E19, P4 (prereg-v1); E8 and registered LOO (GPU); AMENDMENT-REQUESTS 0–6 + Makefile.
**Next (author):** ratify docs/FINAL_CPU_REPORT.md §5, move staging/prereg into prereg/, tag prereg-v1, then the GPU runbook.
