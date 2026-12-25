# Final CPU report — round 4 (2026-12-22)

All CPU tasks are DONE or BLOCKED. Nothing was trained or evaluated on a held-out condition, and no tag was created.
Every number below is read from `results/calibration/*.json`, produced by committed scripts in `analysis/`.

## 1. What is proved

**Frozen B1 statements (`lean/Challenge.lean`, 27 theorems), checked by Comparator with both kernels:**
```
$ PARTIAL_OK=0 bash tools/gates/comparator.sh
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

**Full gate run at the final commit:** `bash tools/gates/all.sh` → `ALL GATES PASSED (LITE=0 PARTIAL_OK=1)`.
- G1: 62 frozen files.
- G4: build.
- G6: 169 theorems use only `Classical.choice`, `Quot.sound` and `propext`.
- G9: 61 blueprint declarations.
- pytest: 61 passed.
- mypy: clean.

**Round-4 statements (`lean/WIP/Challenge2.lean`, 16 theorems, all proved in `lean/FiveAxioms/Round4.lean`):**
- `tools/check_challenge2.py` restates each statement verbatim in `Round4Check.lean`, closed by the proof term. The kernel accepts all 16.
- Tamper test: changing L11's constant from 6 to 5 is rejected.
- Comparator cannot judge these: the lakefile is frozen and has no Challenge2 target.

Each hypothesis and its reason are listed in `state/STATEMENTS.md`. The ones that limit the claims:
- T8 (SGD contraction) assumes co-coercivity, which is not in Mathlib.
- T1.3 assumes a λ = 0 minimiser exists. None exists with one-hot targets.
- T2.5 takes the Hessian-Lipschitz constant as a hypothesis.
- T1.4 covers bounded dictionaries only (V0–V6, V8, V9), not V7.

## 2. What is blocked, and why

| Task | Status | Reason |
|---|---|---|
| T4.2 | BLOCKED(spec) | The statement is not specified well enough to formalise (DECISIONS). |
| B3, E7 | BLOCKED(human) | The agent part is done (plan drafted; predictions and MANIFEST in `staging/prereg/`). The author must approve, move staging into `prereg/`, and tag. |
| E9–E19, P4 | BLOCKED(prereg) | These need prereg-v1 and held-out runs. Commands are in `docs/GPU_RUNBOOK.md`. |
| E8 (attn+MLP, 4-layer GPT; registered LOO) | BLOCKED(gpu) | About 1 800 CPU-hours for the GPT arm alone (runbook §2). |
| Makefile `heldout` target | AMENDMENT-REQUEST | The Makefile is frozen. `tools/heldout.sh` is the guarded equivalent. |
| AMENDMENT-REQUEST 0–6 | PENDING-HUMAN | Earlier rounds: T2.4 ×2, T1.5, T4.1, T7.1, T2.5, T3.2/T3.4. |

## 3. Centre and development numbers

**Centre** (K = 8, T = 64, α = 4, 16 384 docs, attention-only, 5 seeds; `docs/R3_REPORT.md`):

| Quantity | Value |
|---|---|
| S(Bayes), shared data, step 3 000 | 0.00536 (0.00510 to 0.00562) |
| Residual: independent data, converged | 0.00474 (0.00455 to 0.00493), 89% of the total |
| Seed term | 0.00200, so the residual is 2.4× seed noise |
| Under-training share | 6–8% |
| Shared-data share | 3–6% |
| Eval NLL above Bayes | 0.028 nats |

**Development split** (α = 6, 5 seeds):

| Model | Result |
|---|---|
| S(Bayes) | 0.00322 (0.00310 to 0.00333) |
| V8 | E = −0.501 (−0.606 to −0.396) |
| V9 | E = −0.544 (−0.651 to −0.437) |
| V7 (post hoc, context only) | E = +0.072 (+0.053 to +0.090) |
| Wurgaft et al. baseline (E-E), centre | E = +0.023 (+0.017 to +0.029) |
| Wurgaft et al. baseline (E-E), dev | E = +0.023 (+0.021 to +0.024) |

The E-E fit sets γ = 0. That makes it a fixed mixture with about 4% weight on the memorising predictor, which explains about 2% of S.

**E-F dry run of H1** (dev, attention-only): S(Bayes) is 1.82 (1.77 to 1.87) × seed noise. This is labelled DRY RUN and is not a result.

**E-D LOO pilot** (dev, 10 docs × 5 seeds, CRN bitwise-checked):

| Quantity | Value |
|---|---|
| Spearman ρ | 0.137 (one-sided p = 0.17) |
| Calibration slope | 2.36, 95% CI (−19.1, 22.2) |
| Network self-influence vs readout prediction (median ratio) | ≈ 27× larger |
| Masked certificate coverage | 50/50 |
| Masked certificate looseness (median) | ≈ 2 100× |

**E-C SGD timing** (exploratory, dev):
- t₂ grows with log(1/σ₀): 2 366 steps per e-fold, R² 0.74. The σ₀ = 0.005 runs are censored, consistent with the fit.
- t₁ is not a small-init saddle escape: it hits the 20-step monitoring floor for σ₀ ≤ 0.02.
- g₁ is not identified, so the ratio predictions (P2/P3) cannot be assessed.

## 4. Which headline the evidence supports

- **The original thesis** ("zero fitted parameters … as accurately as retraining with a different seed") is **not supported**.
  - No declared variant beats Bayes as a description of the network on dev (V8, V9: E ≈ −0.5).
  - The network sits at 2.4× seed noise from Bayes even with independent data and convergence.
- **The departure headline** is **not registrable** under the author's e_min rule (dev E < 0.10).
- **The alternative headline** ("equals Bayes up to seed noise; predicts per-document effects and phase timing") is supported only in weakened form:
  - "Close to Bayes, within m_bayes × seed noise": supported if m_bayes > 1.9 (centre 2.4, dev 1.8). Without a margin, it is not supported.
  - Per-document effects (H4): **not supported by the pilot.** ρ is not significant, and the magnitudes differ by about 27×.
  - Phase timing: only partly supported. The second-stage escape follows log(1/σ₀); the first stage is not timeable as registered.
- **What the evidence does support:**
  - A machine-checked readout theory (proved, Comparator-accepted).
  - A precise, reproducible measurement that trained transformers on A0 depart from Bayes by a small, structured amount that survives independent data and convergence.
  - Neither the declared readout variants nor the hierarchical Bayesian baseline explains that amount.

  The agent recommends this as the paper's headline. It is the conservative choice.

## 5. Decisions the author must ratify before prereg-v1

1. **The plan.** Register `prereg/PLAN.md` (convergence / alternative headline) and leave `PLAN_departure.md` unregistered, or choose otherwise.
2. **m_bayes for H1–H3.** Dev gives 1.82, centre 2.4. The dry run used a placeholder of 3.0. Choose it before seeing any held-out data.
3. **H4.** Keep, tighten (the slope criterion passes vacuously when the CI is wide: add a CI-width cap or require slope > 0), or demote to
   exploratory given the pilot (ρ = 0.14, magnitude ≈ 27× off). The registered LOO arm also needs the masked certificate (AMENDMENT-REQUEST 1).
4. **H5–H8 definitions.**
   - Define t₁ relative to the run's own initial NLL, not log K.
   - Monitor every step for the first ~500 steps.
   - Decide where g₁ comes from, since it is not identified on the SGD arm.
   - Possibly restrict H5–H8 to t₂.
5. **E-G held-out predictions.**
   - Approve `staging/prereg/predictions`: Bayes and V8 per condition, 1 024 stream-5 docs rather than GRID's 64 (AGENT-DECIDED), and `timing.json`.
   - Move it into `prereg/`, update MANIFEST, then tag plan-frozen and prereg-v1.
6. **Amendments.** AMENDMENT-REQUESTS 0–6 (PENDING-HUMAN) and the Makefile `heldout` target.
7. **Round-4 Lean readings.** All AGENT-DECIDED readings in DECISIONS (L11 constant 6; T1.2b/T1.3 gauge and nondegeneracy; T1.4 bounded
   dictionaries only; T2.5 with L as a hypothesis; T5.x disentangled key; T8 co-coercivity hypothesis), and the WIP location of Challenge2.
8. **Run protocol.**
   - Fix `FIVEAX_THREADS`: bitwise results differ between thread counts.
   - Confirm GPU determinism (runbook §0) before E10.
9. **E-E citations and choices** (DECISIONS, E-E declaration), including the KL direction and parameter bounds, which the paper does not state.
10. **P1 correction.** Chan et al. 2022 is arXiv 2205.05055, not 2205.05671. Kreer et al. (ICLR 2026) was not re-fetched this round.

## 6. Artefacts
- `five-axioms.bundle`: all refs.
- Paper: `paper/main.pdf`, built with latexmk. Numbers come from `paper/generated/numbers.tex`; GPU results appear as `\fxTODO`.
- `docs/GPU_RUNBOOK.md`, `docs/R3_REPORT.md`, `state/STATEMENTS.md`, `state/DECISIONS.md`, `state/STATUS.md`.
