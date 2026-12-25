# Retired thesis (2026-12-23, author's new plan: explain/PLAN_LOCKING_IN.md)

**Retired:** "Five axioms, zero fitted parameters: a machine-checked theory that predicts a trained transformer's next-token distributions,
the effect of deleting any training document, and the timing of its learning phases — as accurately as retraining the model with a
different random seed." (CLAUDE.md "Mission"; CLAUDE.md is frozen, so the text there is unchanged and this file supersedes it.)

**It failed on CPU evidence** (docs/FINAL_CPU_REPORT.md, docs/R3_REPORT.md, docs/D0_REPORT.md):
- The network departs from Bayes: S(Bayes) = 0.00474 (0.00455 to 0.00493) at the centre with independent data and convergence, which is 2.4× seed noise.
- It underweights in-context counts: w(N)/w_Bayes(N) ≈ 0.92 for N ≥ 5 (D0b; 0/5 seeds above Bayes in every bin with N ≥ 5).
- The global convex readout does not describe it: V8 E = −0.50, V9 E = −0.54 on dev.
- The Wurgaft et al. reimplementation explains about 2% of S (E = +0.023).
- LOO pilot: Spearman 0.14 (p = 0.17); network effects are about 27× the readout's.
- Timing: only the second escape follows log(1/σ₀).

**Kept as infrastructure** (not deleted, not weakened): every theorem in lean/Challenge.lean (27, Comparator-accepted) and lean/WIP/Challenge2.lean
(16), proved in lean/FiveAxioms/. They include the unique minimiser and iterate certificate, softmax Lipschitz, the LSE Hessian-Lipschitz constant 6,
the probability-vs-log counterexample, and bounded-dictionary under-confidence. The old prereg/ (PLAN.md, GRID, predictions) stays frozen and unregistered.
