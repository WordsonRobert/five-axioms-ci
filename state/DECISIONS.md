# Decisions

See AUTHOR DECISIONS 2026-12-22 below. Those are decisions, NOT the final sign-off: the author re-signs after D0.
No freeze or tag exists. Everything in `lean/Challenge.lean` and `lean/FiveAxioms/Defs.lean` is an agent draft.

## DECISION-0 Finite sums
Population expectations are weighted sums over a Fintype. Targets are probability vectors, so hard labels, the population
objective and both deletion conventions are instances of one `obj w ex lam`.

## AMENDMENT-REQUEST 0 (T2.4)  Status: PENDING-HUMAN
Renormalised deletion uses regularised per-example gradients, as the runbook's Caveats ask. Proved: `certified_removal_mean`.

## AMENDMENT-REQUEST 1 (T2.4 vs E3/E10)  Status: PENDING-HUMAN
E3 masks a document and keeps the normaliser fixed at n; T2.4 divides by n-m. These are different optimisation problems with
different minimisers, so certifying E10 runs with T2.4 would be invalid. Added and proved `certified_removal_masked`
(bound: ‖Σ_{i∈d} ∇ℓ_i‖ / (λ n)). E10 should use it.
Related: the bounds assume an L2 penalty in the loss. AdamW's decoupled weight decay is not that; E6/E10 must say how λ_eff is defined.

## AMENDMENT-REQUEST 2 (T1.5)  Status: PENDING-HUMAN
Written: adding `sinkSmooth α` (a probability) makes p* representable. False: softmax(W·features) needs log-probabilities.
Counterexample proved in Lean: `prob_feature_not_representable` (p* = 1/10, 1/4, 1/2). Proved replacement:
`log_feature_representable`. Impact: `hhat` and `sinkSmooth` in the dictionary, T1.4, T6.1 and the plateau predictions
of E4/E7 all need the log form, or the claim must become approximate.

## AMENDMENT-REQUEST 3 (T4.1)  Status: PENDING-HUMAN
Strict monotonicity alone does not give M*: `icl_vs_memo_needs_sign_change`. Added F_mem 0 ≤ F_icl 0 and ∃ M, F_icl M < F_mem M, M : ℕ.

## AMENDMENT-REQUEST 4 (T7.1)  Status: PENDING-HUMAN
‖W‖ is Frobenius by convention, so ‖W‖·‖Φ_true - Φ_k‖∞ is too small by up to √P. Proved with the Euclidean feature norm.

## AMENDMENT-REQUEST 5 (T2.5)  Status: PENDING-HUMAN
R₂ bounds the weight error, not the logit error; the logit bound needs a further factor ‖φ‖ (L9).

## AMENDMENT-REQUEST 6 (T3.2, T3.4)  Status: PENDING-HUMAN
T3.2 is stated for a τ with x τ = θ and 0 < x ≤ θ on [0,τ]. T3.4 assumes plateau lengths are log(θ/σ₀)/g + O(1); with only T3.2 at
fixed ε the ratio is off by a factor that does not vanish as σ₀ → 0.

## DECISION-1 Axiom structures A2-A4
The runbook leaves their fields as `...`. The versions in Defs.lean are guesses at the intent. Because each axiom constrains
different fields of `Run`, independence (T6.2) is easy; `consistent` shows all four hold together. "Five axioms" but only A0-A4
are named: A0 is taken to be the data generator.

## DECISION-2 Tooling
- `leanprover/comparator` is deprecated; `lake comparator` (Lean 4.37.1) is used, with bubblewrap and the bundled nanoda.
- Mathlib v4.37.1 is compiled from source (needed modules only): the olean cache hosts are not reachable from this container.
- Woodbury is already in Mathlib; L12 is proved directly in deletion form.
- lean-lsp-mcp, leanblueprint's web build, Aristotle and Goedel-Prover are not installed. Aristotle uploads project files to a third party: author's call.

## DECISION-3 Gate and driver changes
- G7 in the runbook is `comparator || [ $PARTIAL_OK = 1 ]`, which ignores every rejection. Now partial mode judges DONE names and any rejection fails.
- The driver ran as the agent's own user, so the agent could undo chmod. Now the agent must be a different unprivileged user.
- After 3 red iterations work is kept on a `rescue/` branch before the reset. Unknown iteration cost counts as the full per-iteration budget.
- G8 (sorry count) is covered by G5: no sorry outside WIP, and Solution cannot import WIP.

# Findings from calibration (E6), before any registration

## FINDING-1 R <= 1 was produced by overfitting
| centre | JS(seed, seed) | JS(model, theory) | R (95% CI) | R of plain Bayes formula |
|---|---|---|---|---|
| 1 024 docs | 0.0366 | 0.0351 | 0.96 (0.91-1.02) | 0.91 |
| 16 384 docs | 0.0040 | 0.0110 | 2.73 (2.47-3.05) | 1.88 |
(Theory rows: held-out half of the evaluation documents, 5 seeds. Bayes column: all 64 documents, `diagnostics-*.json`.)
At 1 024 docs the models memorise: train NLL 1.545 < Bayes 1.603, eval NLL 1.758 > Bayes 1.608. Seed noise fills the denominator.
The proposed centre is therefore 16 384 docs. Both fits stay in results/calibration.
A perfect theory with independent seed noise would give R near 0.5, so R <= 1 is a lenient bar even without overfitting.
Suggested additions: report JS(seed ensemble, theory), and the fit-free Bayes formula as a baseline.

## FINDING-2 Deletion certificates are nearly vacuous at the fitted lambda
Median bound / actual readout change: ~2 800x at lambda = 1e-5, 66x at 1e-3, 12x at 1e-2 (16 384-doc centre, 8 documents, first 1 024 docs).
"100% coverage" (H4) would hold without being informative. They also certify the convex readout, not the full network, and no
bridge from network to readout is proved (A4 is an assumption).

## FINDING-3 A3's ordering fails for some conditions
Gains computed from the solver are not decreasing in every condition: see `"ordered": false` in prereg/predictions/*.json.
For small alpha or long T the in-context feature has a larger gain than the bigram feature, so a fixed stage order is not what A3 predicts.

## FINDING-4 Two grid axes do nothing
init_scale and weight_decay do not enter the theory's final prediction (lambda_eff is frozen), so those four conditions get identical
predictions. Either map weight decay to lambda or drop the axis from H1-H3. init_scale matters only for absolute timing.

## FINDING-5 Timing law vs optimiser
T3 is about gradient flow/descent. The trainer uses AdamW, whose steps do not scale with the gradient, so log(θ/σ₀)/g is not implied.
E12 needs an SGD arm, or H5-H8 should be claimed for SGD only. `gain` (top singular value of the residual-feature correlation) is
my definition; the runbook does not give one.

# AUTHOR DECISIONS, 2026-12-22
Decided by: the author (wordson). Recorded by the agent from the author's message.
**Hold:** no `make freeze` and no tag until D0 is done and the author re-signs.

**D0** diagnostic on the calibration centre (16 384 docs) only; the held-out grid stays sealed.
a. Residual = seed ensemble - p*, binned by in-context count N_c(s), state frequency, fact frequency.
b. Do attention-only residuals have T1.4's signed shape (overconfident at small N, underconfident at large N)?
c. Refit the theory with (i) Frobenius penalty, (ii) nuclear-norm penalty on the readout, (iii) a dictionary with LayerNorm-normalised hhat. Report S for each.
d. Log every theory variant tried; the paper reports the count.

| Q | Decision |
|---|---|
| Q1 T1.5 | Log features (log sinkSmooth) approved. Linear hhat stays in the attention-only dictionary. T1.4 held until D0b. |
| Q2 T2.4 | E10 uses certified_removal_masked. The mean version stays as a proved theorem. |
| Q3 T4.1 | Both sign conditions accepted for now. Add T4.1b: derive them from the closed forms of F_icl and F_mem. |
| Q4 T7.1 | Euclidean norm approved. |
| Q5 T3.4 | O(1) not assumed. T3.2 replaced by the sharp version: log(θ/σ₀)/g - log(1+εθ/g)/g ≤ τ ≤ log(θ/σ₀)/g - log(1-εθ/g)/g. T3.4 follows from it. |
| Q6 A2 | Approximate, plateau-only: ‖W_t - W*_k‖ ≤ δ₂ on each plateau window, checked by the T2.3 certificate. |
| Q6 A3 | Greedy: next feature = argmax gain among inactive features, gains recomputed at the current plateau. No fixed order. Timing law for GD/SGD only. |
| Q6 A4 | As drafted. |
| Q6 T6.2 | Kept, not headlined. Add empirical independence: for each axiom, the prediction that changes when it is dropped. |
| Q7 | A0 is the fifth axiom. |

**B3:** primary metric squared Hellinger, S(t) = E H²(model,t) - ½ E H²(seed_a,seed_b), for the theory, Bayes, and Wurgaft et al. (E17).
H1-H3: E = 1 - S(theory)/S(Bayes) per architecture, claim E ≥ e_min (set after D0, before registration) and CI lower bound > 0; R secondary.
H4: predicted vs actual network leave-one-out change (Spearman; calibration slope CI contains 1); coverage and tightness secondary.
H5-H8: SGD arm without momentum only; AdamW timing exploratory. New: stage-order reversals where gains predict them (small alpha, long T).
Trainer: L2 inside the loss. init_scale dropped from H1-H3, kept for timing. H12 outside the Holm family.
Development split of 1-2 non-held-out conditions for theory revision.
**Headline:** "the theory explains the transformer's systematic departure from the Bayes-optimal predictor, out of sample, pre-registered".

# D0 done (2026-12-22): docs/D0_REPORT.md. Freeze and tags still held until the author re-signs.
- S(Bayes) at the centre 0.0054 (0.0051–0.0056), 2.6x the seed-noise term. The departure grows with N_c(s): the network under-weights in-context counts at large N (all seeds); small-N overconfidence was not detected.
- 8 theory variants (V0–V7; V7 post hoc): none explains the departure. Best E = +0.002 (V7, which equals Bayes). Ceiling for free count reweighting: E ≈ 0.18.
- Agent choices: S's CI uses document bootstrap plus delete-one-seed jackknife (not a seed bootstrap, which biases S). The nuclear-norm solver is factored L2 with a convex prox-residual check. Evaluation uses 1 024 stream-5 documents.
- Lean, following Q5/Q6: sharp T3.2, T3.4 without the O(1), A2/A3 redefined, a2_of_certificate added; 21 statements. T4.1b not drafted (closed forms missing).
- Trainer: `l2` (coupled) and `optimizer: sgd` added; the defaults reproduce the earlier runs. GRID: the wd axis is replaced by l2; init is timing-only; development split and timing arm added.
- prereg/predictions are stale (STALE.md) and will be regenerated from the signed plan.


# AUTHOR INSTRUCTIONS, round 4 (2026-12-22), recorded verbatim. Decided by: the author.
> AUTHOR INSTRUCTIONS — round 4: finish everything that runs on CPU, unattended.
> Record this whole message in DECISIONS.md under my name. It replaces every "wait for author" step, except the hard limits below.
> 
> GOAL
> Finish every CPU part of the programme without stopping to ask me. Work one task at a time until every CPU task is DONE or BLOCKED after the full escalation ladder. When a question comes up, apply the decision rules below, log the choice as AGENT-DECIDED (pending author ratification), and continue.
> 
> HARD LIMITS (absolute)
> - Never tag prereg-v1. Never train or evaluate on any held-out (test) condition. That waits for my signature and a GPU.
> - Never weaken a statement silently. If one is false or unprovable: prove a counterexample or explain the gap, write an AMENDMENT-REQUEST with the minimal fix, mark the original AMENDED-PENDING, prove the fixed version, and continue.
> - Every CLAUDE.md rule still holds: forbidden tokens, locked tests, one task per commit, gates green before moving on, theory variants declared before scoring.
> 
> STEP 0 — apply round 3
> Implement the round-3 decisions exactly: A3 accumulated-gain law, sharp discrete T3.3, T1.5b, rename A4 to A4EscapeShift, T4.1/T6.2 labelled as lemmas. Re-run Comparator with both kernels, plus the tamper test.
> B1 delegation: once those amendments compile and Comparator accepts them, record "B1 signed — AUTHOR, delegated, conditional on round-3 amendments" and run make freeze. I re-review at the end; any change I make then is an amendment.
> 
> LEAN — prove everything remaining
> Order: L11 → T1.2 at λ=0 (gauge-fixed uniqueness under FeatureNondegenerate) → T1.3 → T1.5b → T2.5 → sharp T3.3 → A3 consequences (the accumulated-gain timing ratios H5–H9 use) → T4.1b closed forms, with the sign conditions derived → T5.1 → T5.2 → T5.3 → T1.4 → T6.1 → T8 → T4.2 (stretch).
> - New statements go into lean/Challenge2.lean, written from the maths in docs/RUNBOOK.md and DECISIONS.md. Commit each statement BEFORE attempting its proof.
> - Keep state/STATEMENTS.md: for each statement, its hypotheses and why each one is needed.
> - T1.4: state only what D0 supports: underconfidence at large N (w(N) < N/(N+α) for N ≥ N₀, with N₀ explicit) for the registered variant's dictionary. The small-N crossing is a remark unless you can prove it.
> - Escalation ladder as in CLAUDE.md. Aristotle is NOT authorised (it uploads files to a third party). Local provers are fine if installable.
> - Blueprint: every proved statement gets \lean and \leanok; leanblueprint checkdecls must pass.
> 
> EXPERIMENTS — CPU only (attention-only model, centre and development split)
> E-A Centre checks (round 3, step 1): seeds with independent data; train to the convergence rule; decompose S(Bayes) into shared-data, under-training and residual parts, with CIs.
> E-B Declare V8 and V9, then score them on the development split. Choose the registered variant by dev-split E and apply the e_min rule from round 3. If dev E < 0.10, keep both plans: PLAN_departure.md and PLAN_convergence.md (the alternative headline).
> E-C SGD arm on the development split: plateau-detection rule, gains, accumulated-gain timing predictions vs observed. Label it exploratory.
> E-D Leave-one-out pilot on the development split: 20 docs × 5 seeds, bitwise common-random-numbers check, masked certificate, H4 statistics end to end. Report tightness.
> E-E E17 Wurgaft et al. baseline: implement it from the paper, fit on calibration only, score on centre and development. Cite the page or equation for every modelling choice.
> E-F Statistics pipeline: implement every test in PLAN.md, lock golden values in tests, and dry-run on development data. Label it DRY RUN and never report it as a result.
> E-G Regenerate all held-out predictions for the chosen variant (E7) and hash them into MANIFEST. DO NOT TAG.
> E-H Write docs/GPU_RUNBOOK.md: exact commands and configs, run counts, measured CPU time per step, estimated GPU hours per arm (held-out grid × seeds × 3 architectures; E10 leave-one-out at ≥200 docs × ≥30 seeds; 4-layer GPT), the E0 determinism check to repeat on the GPU, and a single command (make heldout) that refuses to run until prereg-v1 exists.
> Anything needing the 4-layer GPT, the attn+MLP model on the full grid, or held-out runs: mark it BLOCKED(gpu) with the exact command.
> 
> PAPER
> P1: verify every citation, logging URL and access date in DECISIONS.md.
> P2–P3: a full draft in paper/: intro, setup, axioms, theorems with their Lean names, pre-registration protocol, calibration and development results (labelled as such), a Lean verification section, the competitor comparison on development data, limitations (including the D0 finding and every variant tried), and GPU results as \fxTODO macros. It must build with latexmk.
> 
> DECISION RULES (use these instead of asking me)
> - Ambiguous maths in the runbook: pick the weakest reading that still supports the paper's claim, and log it.
> - A test can't pass honestly: mark it BLOCKED, log why, move on.
> - A CPU job over 2 hours: cut documents before seeds, and log the cut.
> - Two reasonable options and no rule: pick the more conservative one (fewer claims, wider margins), and log it.
> 
> CHECKPOINTS AND STOPPING
> - After every 5 tasks and at the end: git bundle create five-axioms.bundle --all, and update state/STATUS.md (one screen: done, blocked, next).
> - Stop only when every CPU task is DONE or BLOCKED. Then write docs/FINAL_CPU_REPORT.md: what is proved (with Comparator output), what is blocked and why, centre and development numbers, which headline the evidence supports, and the exact list of decisions I must ratify before prereg-v1.

## Agent notes on round 4 (AGENT-DECIDED, pending author ratification)
- **Round 3 was never received in this session** (checked the full session transcript and the repo). Round 4 names its items
  (A3 accumulated-gain law, sharp discrete T3.3, T1.5b, A4 renamed A4EscapeShift, T4.1/T6.2 as lemmas, V8/V9, the e_min rule,
  the convergence rule, "round 3 step 1"). The agent reconstructs each from its name, using the weakest reading that supports the
  paper (round-4 decision rule). Each reconstruction is logged below as AGENT-DECIDED (R3-RECONSTRUCTED). The B1 delegation is
  therefore conditional on reconstructed amendments. The author must check them at the final re-review.
- R3-RECONSTRUCTED **convergence rule**: every 1 000 steps, NLL on 256 monitoring docs (stream 4, never scored). Stop when it improved by < 0.002 nats over the last 2 000 steps; cap 20 000 steps (CPU budget). If the cap binds, the report says "not converged by the rule".
- E-A design: 2x2 = {shared data (stream 2), independent data (stream 100+seed)} x {step 3000, converged}. Same 5 seeds. The schedule prefix property was checked, so the shared 3000-step snapshot reproduces the D0 runs.


# AUTHOR DECISIONS round 3 (received 2026-12-22, after round 4). Decided by: the author. **No freeze, no tags yet.**
This supersedes the agent's R3-RECONSTRUCTED guesses above. Where round 3 and round 4 conflict, the agent follows the more
conservative one: no freeze and no tags until the author signs explicitly.
1. Centre checks now (calibration centre only): (a) 5 seeds with independent training documents; (b) longer training until eval NLL
   changes < 0.001 over the final 20% of steps. Decompose S(Bayes) into shared-data, under-training and residual (architecture) parts,
   with CIs. For registration: independent data per seed, trained to that pre-registered convergence rule. The shared-data component
   is reported separately; it is the target of H4.
2. Declare before scoring; score on the development split only. V8: logits linear in the sink-smoothed frequency
   (N·ĥ + c·Q̂[s])/(N + c), fitted λ and c. V9: V8 plus exponential recency weighting of counts, one decay rate.
   The registered variant is picked by dev-split E.
3. e_min = half the dev-split 95% CI lower bound of E. If dev E < 0.10, do not register the departure headline; draft instead:
   "At convergence the transformer equals the Bayes predictor up to seed noise (T1.5, V7); the theory predicts per-document effects
   (H4) and phase timing (H5–H9)."
4. B1 amendments: A3 accumulated-gain law (Γ_k(f) = Σ_{j<k} gainAt j f·(esc(j+1) − esc j); |Γ_{k+1}(next k) − log(θ/σ₀)| ≤ C;
   no inactive f has Γ_{k+1}(f) > log(θ/σ₀) + C; argmax field dropped). H5–H9: for constant gains g₁ > g₂, (t₂ − t₁)/t₁ → g₁/g₂ − 1
   and t₂/t₁ → g₁/g₂. Sharp discrete T3.3: |n − log(θ/σ)/log(1+ηg)| ≤ C(η,g,ε,θ), uniformly in σ. T1.5b: representable targets ⇒
   every λ = 0 minimiser reproduces them, and λ → 0 minimisers' predictions converge to them. A4 renamed A4EscapeShift. T4.1 and T6.2
   are labelled lemmas in the paper.
5. T4.1b: the agent derives the closed forms of F_icl and F_mem in the finite model; the author reviews them.
6. H10/H11 are dropped from this registration (later prereg-v2).

Agent notes: the three runs started under the reconstructed rule were stopped before finishing. Their partial directories in the
run worktree (/home/user/fa-runs/results/{indep,shared}-*) are left in place because the author stopped their deletion. They are
excluded from all analysis, which reads only runs whose config.yaml has `converge.rule: final20` (configs/ea3).
- AGENT-DECIDED (round-3 rule as implemented): the NLL is checked every 500 steps on 256 monitoring docs (stream 4, never scored), from step 5 000. Stop at the first check s with |NLL(s) − NLL(s')| < 0.001, where s' is the last check ≤ 0.8 s. Cap 30 000 steps (CPU); a run stopped by the cap is reported as not converged.
- AGENT-DECIDED: the development split for V8/V9 scoring is `dev_alpha_6` only (α = 6, not a test value). It uses the registration protocol: independent data, convergence rule, 5 seeds. `dev_facts` is not used: p* is undefined for fact tokens. This is the more conservative choice (fewer claims).
- Round-3 Lean amendments are done; Comparator accepts all 27 statements (Lean kernel and nanoda; tamper test rejected, exit 1). AGENT-DECIDED readings:
  A3AccumulatedGain keeps `fresh` (entering features are new) and drops `gain_pos` and the old restart timing. T3.3 sharp: hypotheses σ ≤ θ, η > 0, and
  "first n" written as `∀ k < n, x k < θ` with `θ ≤ x n`. Explicit constant C = (εθ/(g−εθ) + log(1+η(g+εθ)))/log(1+ηg).
  T1.5b is proved as three statements (exact at λ = 0, rate ‖W₀‖√(2λ/w_i) for every λ ≥ 0, and the λ → 0⁺ limit), via a Hellinger bound on the excess
  cross-entropy. T3.5 `accumulated_gain_ratios` (H5–H9) assumes constant gains, features f₁ then f₂, and esc 0 = 0. T3.4 (restart form) is kept as a
  true theorem, but H5–H9 now use T3.5. The T4.1b model and its closed forms are in docs/T41B.md.
- Round-3 results (docs/R3_REPORT.md):
  - S decomposition at the centre: residual 89%, under-training 6–8%, shared data 3–6%.
  - Dev E: V8 −0.50, V9 −0.54. V8 is selected but E < 0.10, so the departure headline is not registered. prereg/PLAN.md now drafts the author's alternative headline; the departure plan is kept as prereg/PLAN_departure.md (not registered).
  - The alternative's first clause ("equals Bayes up to seed noise") also fails on calibration and dev data unless stated with a margin. AGENT-DECIDED proposal: H1–H3 as S(Bayes) ≤ m_bayes in seed-noise units; the author sets m_bayes.
- Round 4 is paused: the author interrupted the round-4 run. Round 3 said "no freeze, no tags", and the agent follows that. Remaining round-4 work (Lean backlog, E-C..E-H, paper) waits for the author's go-ahead.

# B1 signed — AUTHOR, delegated, conditional on round-3 amendments (2026-12-22)
The author's message "Resume round 4 with the round-3 results; freeze B1 under delegation" confirms the round-4 delegation. The round-3
amendments compile and Comparator accepts them (27 statements, both kernels, tamper rejected; commit ccdbabc). The agent runs
`make freeze`. The author re-reviews at the end; any change then is an amendment.
- The freeze covers tools/gates/protected.txt as it stands, **including prereg/**. To respect it, everything round 4 asks to (re)generate for prereg
  (predictions, MANIFEST, the two plan names) is written to `staging/prereg/` for the author to move in at registration.
  prereg/PLAN.md is the convergence plan; prereg/PLAN_departure.md is the departure plan.
- AMENDMENT-REQUEST (Makefile, protected): add `heldout: ; bash tools/gates/prereg.sh && bash tools/run_heldout.sh`. Until then the
  same guard is `tools/heldout.sh`, which runs the strict prereg gate first; fiveax.run also refuses held-out splits before prereg-v1.
- E-D (AGENT-DECIDED): the LOO pilot uses **10 docs × 5 seeds**, not 20 × 5. 100 deletion runs at about 6 CPU-min each would take more than 2 h on 3 cores;
  per the round-4 rule, documents are cut before seeds. Bases = the converged dev runs. Deletion runs use the base's final step count (fixed
  steps, CRN). Docs 0–9 of each seed's own training set. One empty-deletion run (seed 0) checks bitwise CRN against the base.
- AGENT-DECIDED (round-4 Lean): new statements are in `lean/WIP/Challenge2.lean`, not `lean/Challenge2.lean`. The frozen forbidden-token gate allows `sorry`
  only in WIP/ and Challenge.lean, and the lakefile (frozen) has no Challenge2 library, so Comparator cannot judge them. Replacement check:
  `tools/check_challenge2.py` copies each statement verbatim into `FiveAxioms/Round4Check.lean` with the proof term `Proved2.<name>`. The kernel then
  checks the statement exactly as written.
- AGENT-DECIDED readings (weakest that supports the paper; details in state/STATEMENTS.md):
  - L11: explicit constant 6, from ℓ^∞ to entrywise ℓ¹.
  - T1.2b, T1.3: FeatureNondegenerate = weighted features span ℝ^ρ; gauge = zero column sums. T1.3 assumes a λ=0 minimiser exists; it does not with one-hot targets.
  - T1.4: stated for every dictionary whose features are bounded uniformly in N. This covers V0–V6, V8 and V9, but not V7 (whose log feature is unbounded). N₀ is explicit.
    Under the convergence plan V7 reproduces Bayes, so T1.4 says the bounded dictionaries cannot.
  - T2.5: stated with a Hessian-Lipschitz constant L as a hypothesis. A concrete L for `obj` (L11 times Σ w‖φ‖³) is not derived.
  - A3 consequences: greedy order up to (L+C)/(L−C), and the reversal criterion (contrapositive of `none_early`).
  - T5.1–T5.3: the key feature is disentangled (coordinate `pk`, zero outside d); deletion is masked (trainer E3). κ = b²(1−1/K)/(4λ), c₀ = 1/(2b²).
  - T6.1: the hard-attention limit, plus an explicit rate.
  - T8: assumes the co-coercivity inequality (Nesterov Thm 2.1.12) as a hypothesis on each gradient map; Mathlib does not have that inequality.
  - T4.2 (stretch): not formalised. The runbook gives no ODE beyond "simplified two-feature", so it is BLOCKED(spec).
- E-C declaration (AGENT-DECIDED, written before any E-C run; exploratory):
  - Arm: dev split (α=6), attention-only, SGD without momentum. lr 0.3 is chosen by the lr pilot (0.1, 0.3, 1.0 on the centre; 1.0 diverged).
    σ₀ (init_scale) ∈ {0.005, 0.01, 0.02, 0.04}, seeds 0–2, independent data (stream 100+seed), fixed 8 000 steps. Monitor NLL every 20 steps on
    256 stream-4 documents; the converge block is used only to record it (tol 0, so it never stops).
  - Escape-time rule: theoretical plateau levels are L0 = log K, L1 = NLL of the global bigram Q[s], and L2 = Bayes NLL, all on the monitoring docs.
    t₁ = first monitored step with NLL ≤ (L0+L1)/2; t₂ = first monitored step with NLL ≤ (L1+L2)/2. A run that never crosses is reported as censored.
  - Predictions (A3 with constant gains, T3.5 and greedy_order):
    (P1) each t_k is affine in log(1/σ₀); the slope estimates 1/g_k.
    (P2) t₂/t₁ moves toward ĝ₁/ĝ₂ as σ₀ decreases.
    (P3) (t₂−t₁)/t₁ moves toward ĝ₁/ĝ₂ − 1.
    The gains are estimated from the slopes (no CPU-feasible independent estimate), so P2/P3 test the internal consistency of A3, not an
    independent gain prediction. Labelled exploratory; not a test of H5–H8.
- E-E declaration (written before fitting or scoring). Source: Wurgaft, Lubana, Park, Tanaka, Reddy, Goodman, "In-Context Learning Strategies
  Emerge Rationally", arXiv:2506.17859v2 (v1 21 Jun 2025), NeurIPS 2025. PDF read 2026-12-22 from https://arxiv.org/pdf/2506.17859v2.
  Implementation: analysis/e_e.py. Modelling choices, each cited:
  - Predictor h = σ(η)·M + (1−σ(η))·G (Eq. 5; App. D.2, Eqs. 9–10).
  - M = posterior predictive with a discrete prior on the D training tasks (Eq. 1). The Markov version of their Balls & Urns M (App. G.1, p. 29):
    the posterior weight of task d is ∏ P_d(x_i, x_{i+1}) over context transitions, and the prediction is Σ_d w_d P_d(x_t, ·). The bigram
    extension is ours; the paper calls it "straightforward" (Limitations, Sec. 7). Tasks are the per-document transition matrices of the run's
    own training stream (D = 16 384).
  - G = posterior predictive under the true task prior (Eq. 2). For A0 that is the Dirichlet(αQ) posterior predictive, i.e. our Bayes p*,
    the analogue of "counts + pseudo-count" (App. G.1, p. 29–30).
  - η(N, D) = γ N^{1−α_w} ΔL(D) − ΔK(D)^β with ΔK(D)^β := log 2·(K_M^β − K_G^β) and ΔL := L_G − L_M on training sequences (Eq. 4; App. D,
    Eq. 8). N = training iterations (Sec. 4, "trained for N iterations").
  - ΔL is the mean per-token NLL on 256 training documents of the run's stream, as a median of means over 16 blocks (App. F.2, "median of means").
  - K is the smallest compressed size, in bits, of the predictor's cleaned source plus its arrays (delta-encoded), over lzma(preset 9|EXTREME),
    bz2(9), brotli(11, TEXT) and zstd(22) (App. F.2, p. 28). M's arrays = the D task tables (float32); G's arrays = Q and α.
  - Three free parameters (α_w, β, γ), fitted by L-BFGS-B (scipy, maxiter 1000, maxfun 2000, tolerances 1e-7) minimising the mean KL between
    the transformer and h (App. F.2, "How fitting is done"). The KL direction is not stated; AGENT-DECIDED KL(transformer ‖ h).
    Bounds (not stated in the paper; AGENT-DECIDED): α_w ∈ [0, 0.999], β ∈ [0, 2], γ ∈ [0, 1e6].
  - Fit on calibration only: centre runs (shared and independent data, step 3000 and converged), 512 stream-5 docs. Scored with our metric
    (S, E vs Bayes, same CIs) on the centre (1 024 stream-5 docs) and on dev (α=6, 1 024 stream-5 docs). The paper's symmetrised KL (F.2) is
    reported alongside.
  - Known mismatches, reported: (i) the paper evaluates ID sequences from seen tasks (Limitations), whereas every A0 evaluation document is an
    unseen task; (ii) D is fixed in our runs, so ΔK is constant and (α_w, β, γ) are weakly identified. The oracle per-checkpoint mixture weight
    is reported as the best any parameter setting could do.
- P1 citation check, 2026-12-22. Metadata read from each arXiv abstract page (https://arxiv.org/abs/<id>, accessed 2026-12-22):
  - 2506.17859 Wurgaft, Lubana, Park, Tanaka, Reddy, Goodman, "In-Context Learning Strategies Emerge Rationally". v1 21 Jun 2025; v2 26 Jun 2025.
    The PDF used for E-E is v2. Venue NeurIPS 2025, per RUNBOOK sources (mlanthology); not re-checked.
  - 2402.14735 Nichani, Damian, Lee, "How Transformers Learn Causal Structure with Gradient Descent" (ICML 2024, PMLR 235).
  - 2402.11004 Edelman, Edelman, Goel, Malach, Tsilivis, "The Evolution of Statistical Induction Heads: In-Context Learning Markov Chains".
  - 2409.10559 Chen, Sheen, Wang, Yang, "Unveiling Induction Heads: Provable Training Dynamics and Feature Learning in Transformers". Cited as a preprint.
  - 2405.11751 Lu, Letey, Zavatone-Veth, Maiti, Pehlevan, "Asymptotic theory of in-context learning by linear attention".
  - 2502.09863 Karkada, Simon, Bahri, DeWeese, "Closed-Form Training Dynamics Reveal Learned Features and Linear Structure in Word2Vec-like Models".
  - 2506.12965 Mlodozeniec, Reid, Power, Krueger, Erdogdu, Turner, "Distributional Training Data Attribution: What do Influence Functions Sample?".
  - 2609.32380 Nautiyal, "Traceprop: Training Data Attribution in a Single Pass". Single author.
  - 2512.09103 Li, Li, Chen, "Natural Geometry of Robust Data Attribution: From Convex Models to Deep Networks".
  - 2402.02364 Hoogland, Wang, Farrugia-Roberts, Carroll, Wei, Murfet, "Loss Landscape Degeneracy and Stagewise Development in Transformers".
  - 2106.15933 Jacot, Ged, Şimşek, Hongler, Gabriel, "Saddle-to-Saddle Dynamics in Deep Linear Networks…".
  - 2311.08360 Singh, Chan, Moskovitz, Grant, Saxe, Hill, "The Transient Nature of Emergent In-Context Learning in Transformers".
  - 2312.03002 Reddy, "The mechanistic basis of data dependence and abrupt learning in an in-context classification task".
  - 2306.15063 Raventós, Paul, Chen, Ganguli, "Pretraining task diversity and the emergence of non-Bayesian in-context learning for regression".
  - **CORRECTION**: RUNBOOK lists Chan et al. 2022 as 2205.05671. That id is "RepSR" (Wang, Dong, Shan), an unrelated paper. The correct id is
    2205.05055: Chan, Santoro, Lampinen, et al., "Data Distributional Properties Drive Emergent In-Context Learning in Transformers". The paper uses 2205.05055.
  - Feldman 1906.05271 "Does Learning Require Memorization? A Short Tale about a Long Tail"; Feldman & Zhang 2008.03703 "What Neural Networks
    Memorize and Why" (cited for feldman_corollary).
  - Kreer et al., ICLR 2026 (mlanthology). The page was not re-fetched in this round; it was verified in the RUNBOOK sources.
- E-E result (results/calibration/e_e.json): fitted (α_w, β, γ) = (0.200, 0.111, 0). γ hits its lower bound, so η is constant and h is a fixed
  mixture with σ(η) ≈ 0.041 on M. E = +0.023 (0.017 to 0.029) at the centre and +0.023 (0.021 to 0.024) on dev. It is marginally better than Bayes, but
  explains about 2% of S. With D fixed and γ = 0, (α_w, β) are not identified separately; only the constant weight is. Reported as such.
- E-C rerun (AGENT-DECIDED, 2026-12-22 ~16:45). The first E-C launch ran at 4 intra-op threads per process (env.json "threads": 4) on a 4-core
  box with ~10 busy processes. OpenMP spin-waiting made SGD steps 1.24 s instead of 0.04 s (measured: trainer.train, E-C config, 150 steps, 4 vs 1
  thread). After 2 h the runs were at step ~2 000 of 8 000, and the queue would have taken about a day. The agent stopped its own E-C processes.
  The partial dirs sgd-sig0.005-s{0,1,2}-*T1435* have no metrics.json, are left in place and are excluded. It added FIVEAX_THREADS to fiveax/run.py
  (torch.set_num_threads; the count is recorded in env.json) and reran all 12 E-C configs, unchanged, at 1 thread. Protocol, rule and predictions are unchanged.
  FINDING for the GPU runbook: final weights differ bitwise between 1 and 4 CPU threads (same seed, same data). CRN/LOO comparisons must fix the thread
  count (and on GPU, the deterministic settings) across base and deletion runs. All LOO bases and deletions so far ran with the same setting.
- E-D result (results/calibration/e_d.json; pilot, dev split, 10 docs × 5 seeds, V7 readout λ=0.001, c=8 fitted on the run's own 16 384 docs):
  Spearman ρ = 0.137 (one-sided p = 0.17). Calibration slope 2.36, 95% CI (−19.1, 22.2); "contains 1" holds only because the CI is uninformative.
  Mean self-influence: network 0.00244 nats, readout 0.000098 (median ratio ≈ 27). Masked certificate covers 50/50, median looseness ≈ 2 100×.
  Approximation, logged: the readout's Q̂ feature is computed with the deleted document included (its effect is O(1/n)). Reading: as
  pilot evidence, H4 as registered (ρ > 0 and slope CI ∋ 1) would probably fail on ρ, or pass vacuously on the slope. The author may want to
  tighten H4's slope criterion (e.g. a CI width cap) before prereg-v1; this is listed in FINAL_CPU_REPORT.
- E-C result (results/calibration/e_c.json; exploratory, rerun at 1 thread). Levels on the monitoring docs: L0 = 2.079, L1 = 1.823, L2 = 1.684.
  (P1) t₂: holds in direction. Slope 2 366 steps per e-fold of 1/σ₀, R² 0.74 (σ₀ 0.01–0.04). σ₀ = 0.005 is censored in 3/3 runs (no crossing by 8 000),
  consistent with the fit's extrapolation (≈ 8 900). (P1) t₁: fails as a test. t₁ = 20 (the first monitored step) for σ₀ ≤ 0.02 and 140–300 at σ₀ = 0.04
  (larger init, later crossing: large-init outputs start above log K). The first stage is not a small-init saddle on this arm. g₁ is not identified, so
  (P2)/(P3) cannot be assessed. Implications for the author before registering H5–H8: (a) monitor every step for the first ~500 steps; (b) define
  t₁ relative to the run's own initial NLL, not log K; (c) H5–H8 ratio predictions need g₁ from an independent source, since the first stage may be
  too fast to time. Listed in FINAL_CPU_REPORT.

# NEW PLAN — "Locking In" (author, 2026-12-23): explain/PLAN_LOCKING_IN.md (verbatim copy of the author's upload)
The author's message: "Do this da this the new plan". The old thesis is retired (docs/RETIRED_THESIS.md). Constraints carried over: CLAUDE.md rules
and the frozen files (62, `make freeze`). Deviations forced by the freeze (AGENT-DECIDED, the more conservative reading):
- The plan's `prereg/EXPLAIN_PREREG.md` → `explain/EXPLAIN_PREREG.md`, because prereg/** is frozen. Its SHA-256 goes in explain/HASHES and in each bundle.
  Later changes go to `explain/AMENDMENTS.md`.
- The plan's "Statements/Explain/*.lean, Comparator-registered": comparator.json and lakefile.toml are frozen, so new Comparator targets cannot be
  registered. Statements go in `lean/WIP/Explain*.lean`, committed before their proofs. Proofs are checked as for Challenge2: a generated check file
  restates each statement verbatim, closed by the proof term, and the axiom audit (G6) covers it. AMENDMENT-REQUEST (lakefile + comparator.json,
  protected): add an `Explain` lean_lib and register its theorem names, so Comparator judges them with both kernels.
- The plan's forbidden list adds ofReduceNat and trustCompiler to the frozen scan; the agent's own check (tools/check_explain.py) also greps for them.
- E1 result (results/explain/gate-ms.json): the M-S gate PASSES in 5/5 seeds. Bin N ≥ 8: w_net = 0.416–0.547 against Bayes 0.732. Bin 5–7: 0.273–0.456
  against 0.592. Same sign as A0, larger in size (A0 ratio ≈ 0.92; M-S ≈ 0.6–0.75). Mean H²(net, Bayes) is 0.0067–0.0172 across seeds. Seed 3 stopped at
  the first convergence check (step 5 000). Steps: 9 500, 13 000, 10 000, 5 000, 11 500. No grid move is needed. The Tier-1 target stays seed 0 (pre-registered).

### AMENDMENT-REQUEST X-REG (Locking In)
Frozen decl: none changed. Requested change to protected files: add the Locking-In statements to `comparator.json` (and, if Comparator needs
it, a `lean_lib` entry for the Explain modules in `lakefile.toml`). Statements: `FrozenX.*` in `lean/WIP/Explain.lean` (18), checked by
`lean/FiveAxioms/ExplainCheck.lean`, and `FrozenX.a0_layer1_leak` in `lean/WIP/A8.lean`, checked by `lean/FiveAxioms/A8/Check.lean`. Added under A9/A10 (same request): `FrozenX.a0s{1..4}_layer1_leak` (`lean/WIP/A8.lean`, checked by
`lean/FiveAxioms/A8/S{k}/Check.lean`) and `FrozenX.a0_l2b_30` (`lean/WIP/L2B.lean`, checked by `lean/FiveAxioms/L2B/Check.lean`; `a0_l2b`
at N = 56 is BLOCKED(cost), not registered).
Direction: equivalent (registration only). Why: Claude may not edit `comparator.json`/`lakefile.toml` (rule 1). Until then the statement
match is kernel-checked by the Check modules, and G6 audits axioms. Impact on paper claims: none beyond "Comparator-accepted" wording,
which the paper does not use for these statements. | Status: PENDING-HUMAN
**Status update 2026-12-24: PARTIALLY APPLIED (22 generic names) — applied under explicit author authorisation.** The author reviewed
docs/XREG_REVIEW.md and authorised, once, `tools/apply_xreg.sh --generic-only`; the agent ran it. Result: WIP.ChallengeX and SolutionX built,
22/22 names axiom-clean, 3 edited + 209 closure files made read-only, `/etc/fiveax/FROZEN.sha256` refrozen (OK G1, 269 files).
G7: `PARTIAL_OK=0 bash tools/gates/comparator.sh` on all 49 names (27 Frozen + 22 FrozenX): "nanoda kernel accepts the solution",
"Lean default kernel accepts the solution", "Your solution is okay!" (80 s; log results/explain/xreg-comparator-generic.log).
Caveats: run as root and against the existing pre-built `.lake`, not a clean one (Comparator assumptions 3 and 5). The protected files were written
by the author-authorised script; the guard hook checks Claude's own tool calls and did not block it. Still PENDING (author: later, on a machine
with enough memory): the 5 A8 seed theorems and `a0_l2b_30` (re-run tools/apply_xreg.sh without --generic-only).

### AMENDMENT-REQUEST L2B-N (A10)
Frozen decl: `FrozenX.a0_l2b` (`lean/WIP/L2B.lean`, agent-declared under A10; not in Challenge.lean) | Proposed new statement:
`theorem a0_l2b_30 : X.L2Stmt L2B.D0.θ A8.D0.lam L2B.D0.dhat 30` | Direction: weaker (query positions 1 ≤ i ≤ 30 instead of
1 ≤ i ≤ 56; same Δ̂ table, same keys j ≤ i, all contexts).
Why the frozen version cannot be done honestly: the claim is not false. The corrected kernel pilot (L2B_DESIGN addendum I) extrapolates
N = 56 to about 54 CPU-h, above the pre-registered 30 CPU-h abort, and both pre-registered redesigns are used up. The PREREG_L2 rule then
gives BLOCKED(cost). The A10 ladder's "shrink" rung allows the largest N within a 1.5× margin of the cap, which is N* = 30.
Impact on paper claims: the layer-2 score theorem covers the first 30 query positions (keys j ≤ i), not 56. The error budget for
i ≤ 56 stays a twin (checker-mirror) result. | Status: AMENDED-PENDING (original), PENDING-HUMAN (amendment)

### X-REG review package (2026-12-24)
What: docs/XREG_REVIEW.md + tools/apply_xreg.sh (human-only, not run by the agent). Comparator takes one challenge and one solution module,
so the request adds wrappers `WIP.ChallengeX` (imports `Challenge` + the FrozenX statement files) and `SolutionX` (imports `Solution` + the
check modules), two non-default `lean_lib`s, and protects the 209-file challenge closure (Comparator trusts it). WIP/Explain.lean and
WIP/A8.lean now import only definition modules (statements unchanged; ExplainCheck regenerates byte-identical). `a0_l2b_30` is registered
only after its kernel run completes (SolutionX gains the import then). TASKS.md XREG1/XREG2 make G7's partial mode see the names.
Alternatives rejected: a second comparator config (needs an edit to protected tools/gates/comparator.sh); importing the root `FiveAxioms` into
the challenge (puts proofs in the trusted base and clashes with ExplainCheck names).

### FC0 (2026-12-24): Phase FC pre-registered
What: explain/FC_PREREG.md + lean/FiveAxioms/FCDefs.lean (full A0 net/M logits, FCStmt, FCMarginStmt) + HUMAN_ACTIONS queue + FC/CX tasks.
Choices (all before any FC computation; see AMENDMENTS FC-A0):
- The table cap was raised from the plan's 9,568 (infeasible) to 258,048 = one M table.
- M′₃ was redefined as the atom-keyed query.
- The error metric is the centred ℓ∞ gap.
- FC-T1 is scoped to I* ∈ {30, 56}.
- Decision streams are derived from this commit's sha.
Alternatives rejected:
- Keeping 0.25×params, which would make R0 impossible by construction.
- Choosing the cap after seeing FC1/FC2 numbers, which would be post hoc.
External compute and pushes are HA entries only (author: keep everything private).

### CX1 (2026-12-24): GitHub compute dropped for a private Azure VM (author decision)
Author: "Ok so can we say fuck it to the git compute and use azure's compute?" The GitHub workflow is now manual-dispatch only. The plan's
throughput tier (Actions shards) is removed, and bulk kernel work runs in this container. The trust tier (gold) runs on the author's Azure
VM via scripts/vm/gold.sh, with bundle in and tarball out, and nothing is pushed.
Verified: the local lean/lake/leanchecker binaries are byte-identical to the official v4.37.1 release, so the VM can hash-check its
elan install.
Choice: the solution is pre-built in the VM before Comparator runs, to control memory. This is a recorded deviation from Comparator's
strict assumption 2 and is irrelevant for non-adversarial code.

### HA update (2026-12-24, author): Azure unavailable; GitHub run left alone
Author: "Azure isn't working currently and git if it's running let it run and if not let it just die".
- All compute stays in this container. Labels stay "agent-checked (Lean)"; "gold" waits for a VM.
- The GitHub run is not touched, and the agent only reads `ls-remote`.
- Consequence: CX3 (N = 56, roughly 4× the N = 30 cost) runs locally after CX2 finishes, within the 150 CPU-h cap.

### FC2 (2026-12-24): rung choice and the mechanism-intermediates reading (diagnostics only; no DECISION stream touched)
- **What.** For the R2 rungs, E reads M′'s own intermediates: its layer-1 attention rows, its LN2 σ per position, its layer-2 attention row
  and its final residual. Projections of h1 onto ≤ 16 fixed directions come from (token, position) tables mixed by that layer-1
  attention, which costs O(T) per position. This applies FC_PREREG §3 ("M's own exact intermediate quantities", counted in DL(M′)) to M′.
- **When it was fixed.** After the R0/R1 misses and the oracle cap, on stream 8 only. The oracle shows M and M′₁ cannot reach 0.85 under
  any interval-box E (0.658 / 0.672), so skipping M′₁ follows the ladder rule "a rung runs only if the previous one misses".
- **Tuning.** Rank 16 is the prereg cap, not tuned. The design was iterated on 500 dev documents, then validated on 20k documents of the
  same diagnostics stream. No threshold was tuned, so Thresholdout was not needed.
- **Alternatives rejected.**
  - λ-only leak bounds for M′₂: the LN2 σ lower bound goes ≤ 0, which makes them vacuous.
  - Using the network's own query or layer-2 quantities: not allowed; that would be the network.

### FC3 (2026-12-24): FC-DEF-E frozen in DSL form; rung M′₂ (diagnostics only)
- **What.** `explain/FC_DEF_E.md` freezes E as `fiveax/fc/dsl.py` (sha-pinned) for rung M′₂, decided by the ladder rule (first rung reaching 0.85 on stream 8).
- **DSL rewrite.** The FC2 twin projected M′'s layer-2 input onto the rank-16 frames with 64-wide products, which the prereg rules out for E.
  - `dsl.py` instead reads (token, position) tables mixed by M′'s layer-1 attention. This is the mechanism the FC2 entry already declared.
  - It equals the twin to 4.5e-10 relative, with 0 flips.
- **What E reads from M′ (recorded explicitly).**
  - Layer-1 attention matrix, LN2 σ per position, layer-2 score row (pre-softmax, the attention row in logit form), layer-2 attention row, LN_f σ, logits.
  - All are M′'s own intermediates, counted in DL(M′), per FC_PREREG §3 as applied to the rung in FC2.
- **Table format.** Point rationals plus one certified radius per table, so that one entry is one rational under the table cap. The alternative, per-entry interval pairs, would double the entry count to 347,760 > 258,048.
- **DL reported honestly.** DL(E) + DL(M′₂) ≈ 28.0 Mbit vs DL(weights) ≈ 1.95 Mbit. No compression claim will be made.
  - Table points are full float64 dyadics. A coarser grid would cut DL(E) about 2× and was not pursued: DL is reported, not gated.
- **No tuning.** No threshold or quantitative choice was tuned for FC3, so Thresholdout was not queried.
- **Gate miss in FC2, found here.** Commit 6d228ac recorded passing gates, but `mypy fiveax` (strict) then reported 23 errors in fiveax/fc. Under pipefail that stops `tools/gates/all.sh` before G12/13.
  - FC3 fixes them with annotations only: explicit Tables attributes, typed helpers instead of lambdas, and a typed Cholesky list.
  - No numerics changed: the fc3-dsl s0 rerun is bit-identical (max relative 2.1754e-11, coverage 0.890067).
  - The FC2 commit message is left as it is. History is not rewritten.

### Author review of FC2 (2026-12-24)
- **FC-A2:** APPROVED (quoted in AMENDMENTS FC-A2). The original criterion is now AMENDED, and its numbers stay reported.
- **The mechanism-intermediates reading (FC2 entry above):** accepted. Author's words: ""E reads M′'s own layer 1": fine. This is the pre-declared ladder working as designed, done on diagnostics only, with no decision data touched."

### FC-A3 / FC-A4 (2026-12-24)
- **FC-A3 applied (author decision):** M′₂ is rule-defined from the weights plus a stored 64 × 16 projection.
  - The rule is not bit-identical to the stored table (rounding-level differences, and the exact rule is irrational).
  - E's tables were rebuilt, and the FC2 soundness and coverage checks rerun on stream 8: decision-relevant numbers are identical (AMENDMENTS FC-A3).
- **FC-A4 requested:** the Lean FC-T5 shape `FC5Stmt` for M′₂. Review sheet `explain/FC_T5_REVIEW.md`. Not registered.
- **Kept as instructed:** the `rho2` factor 2 is unchanged.
- **Rank Pareto (descriptive, no new rung):** ranks 4 and 8 cover under 0.03, rank 16 covers 0.89 or more. The loss comes mostly from the bound's looseness to the query tail, not from the actual error.
- **Default kept:** the FC3-frozen code path (`Vp=None`) is kept, so the FC2/FC3 results stay reproducible. DECISION runs use `Vp=V` (FC_DEF_E.md).

### FC-A4 approved with conditions (2026-12-24)
- Instance theorems only. E_s (the Lean evaluator of dsl.py) and V_s go in protected, hash-pinned files at FC6. Registration happens after that, not now.
- Biases and scaling are confirmed (review sheet §3b). The netLogits Lean ↔ PyTorch table is in `explain/FC_NET_TABLE.md`, with a numerical cross-check: PyTorch float64 vs the Lean-mirror `fwd`, max 3.6e-15.

### CX2 / XREG2 done (2026-12-24)
- All 345 L2-B kernel modules pass locally. `#print axioms FrozenX.a0_l2b_30` gives the three standard axioms. `l2b-kernel.json`: 17.2 CPU-h, 3 OOM retries.
- **Import placement:** `import FiveAxioms.L2B.Check` is added to `lean/SolutionX.lean` only. Adding it to `lean/FiveAxioms.lean`, a default target, would make every gate build load and replay about 2.3 GB of lake traces. A first attempt at `lake build FiveAxioms.L2B.Check` was killed at the memory limit for this reason, and its replayed log reached 22 GB before it was deleted. The olean was finally produced by a lake run that was stopped by the agent once Check.olean existed (Check.olean is newer than Main and every K olean). The axiom print is from that olean.
- **Gold** (an independent clean rebuild) remains HA-003. Label: "agent-checked (Lean)".

### FC6 design (2026-12-24): `explain/FC6_DESIGN.md`
- **Precision:** the frozen FC3 table radii are about 7e-14, below what P = 26 boxes can certify. FC6 uses P = 64 boxes. Rejected: widening the frozen radii, which would change E after the freeze.
- **Evaluator:** the Lean E_s is a rational-interval mirror of dsl.E_dsl, with a Python exact-integer mirror for the FC7 audit. dsl.py stays the frozen definition, and differences between Lean E and dsl E on the audit sample will be reported.
- **Status:** FC5 is IN-PROGRESS. The generic lemmas and the pointwise assembly are done; the `fc_sound` composition depends on E_s. FC6 is IN-PROGRESS.

### FC6 H/V tables (2026-12-24)
- **Precision run condition:** the frozen tables were built with `FC_IV_LONG=1` (80-bit intervals). A regeneration without it gives different tables (max radius 1.47e-10 against the frozen 7.16e-14). The generators assert both the variable and the frozen fingerprint, so a certificate cannot be produced against the wrong tables.
- **Lean radius:** each Lean radius is `⌈r·2^k⌉/2^k`. It is at least the frozen r and exceeds it by less than 2^-200. The theorems state the Lean radius.
- **V tables:** the LN1 σ (irrational) is bracketed at 2^-128 by an integer squaring check. The table entry is then checked at both ends of the bracket, and monotonicity in 1/σ covers the interior. No float is trusted anywhere in this chain.
- **Imports:** HTab and VTab for both seeds are imported in `lean/FiveAxioms.lean`, about 214 MB of oleans. Unlike L2B.Check, they load in under 3 GB.

### FC6 R tables (2026-12-24)
- **Exact form of R1:** `cent R1 = Y + tW` with t = 1/σ1 over the certified LN1 bracket; W (x1) is stored per (a, i) and kernel-equal to its definition, so the only irrational quantities (σ1, σ(R1)) enter through integer squaring brackets.
- **Corner checks:** `ln0(R1)·al_k = (Y·al + t W·al)/σ(R1)` is monotone in t and in 1/σ(R1) separately, so the four corners of the (t, σ) box bound it; checked at 2^-(Q+SBa) without division.
- **Chunking:** 8 atoms per theorem for the x1 rows and 16 for the records keep every module under 4.6 GB (the first 32-atom pilot peaked at 11.3 GB and was stopped).

### FC6 imports and lake logs (2026-12-24)
- **Finding (measured):** lake 4.37 (`Lake/Build/Module.lean`, `fetchImportInfo`) zips the import-info job of every direct import into a module's job, and job logs are concatenated. The module-system warnings that `FiveAxioms/Defs.lean` (protected; non-module; imports Mathlib) emits are therefore re-printed once per weighted import path: log(M) ≈ own(M) + 2·Σ log(d) over the direct imports d, which gives 3^depth with flat imports and 2^depth with chains. A scratch experiment (5-module chain vs flat, `WIP/LX`, deleted) and the measured replay counts of R_k, NX_k and RTab match this model exactly (up to a constant factor of 2).
- **Consequence:** with the R tables in `lean/FiveAxioms.lean`, a gate `lake build` printed 1.4·10^8 lines (28 GB `.gate_build.log`, disk full) and lake peaked at 12.3 GB (killed by the memory limit). With E and G aggregators added it would reach about 10^9 lines.
- **Earlier flat-imports change superseded:** `analysis/flat_imports.py` kept lake *trace files* small but maximises the printed log. Generic modules now use minimal imports, the transitive reduction of their closure (`analysis/min_imports.py`; same environment). The table generators keep their current headers: the leaves are built and changing a header rebuilds them.
- **Default target:** `lean/FiveAxioms.lean` = the HEAD import list plus the generic FC6 modules (RChk, RSem, RRow, PChk, PSem, GChk, GAlg, GSem, MatL, EChk, ESem, EAlg, EInst; EInst brings the E_s definition and `Es_FC5`). Model: about 13M printed lines (HEAD about 7M).
- **Certificate trees** (per-seed R/P/E/G tables and the instances `FC/T<s>/EInst.lean`) are outside the default target, as with L2B.Check (above). Leaves are built by `lake build` one module at a time. Aggregators ETab and GTab and the instances are compiled by `analysis/fc6_certs.sh` with `lean -o` into `lean/.lake/certs` (same binary, imports and leaf oleans; no lake job log). That script also prints the axioms of `fc5_s<s>`, `fc5m_s<s>`, the table theorems and the Gram certificates into `results/explain/fc6-certs.txt`. This is a weaker guarantee than G4/G6: the gates do not run it. It is listed in the FC6 review sheet as a human check.
- **Requested protected change (one line, no statement affected):** add `allowNonModules = true` to the `FiveAxioms` `[[lean_lib]]` in `lean/lakefile.toml`. Lake then emits no module-system warnings for this library (`LeanConfig.lean:283`), the log growth disappears, and the certificate trees and instances can join the default target and the G4/G6 gates. Status: PENDING-HUMAN.

### FC4 mass-accounting categories (declared 2026-12-25, before any FC4 computation)
- What: the plan (FC_PLAN §4 FC4) names the layer-2 categories matched-key, leak, partial-match, sink, other but does not
  define them. Fixed here, token-structural and fit-free. For query position i and key j ≤ i, each key gets the first
  category that applies:
  1. sink: j = 0;
  2. matched-key: j ≥ 1 and x_{j−1} = x_i (the key M's induction channel reads; `x_l2_common.matched`);
  3. leak: j ≥ 2 and x_{j−2} = x_i (a match reachable only through layer-1 attention leaking from j−1 to j−2);
  4. partial-match: j ≥ 1 and x_j = x_i (the query token matches the key's own token, not its predecessor);
  5. other: every remaining key.
  Mass of a category = sum of the network's layer-2 attention a2[i, j] over its keys (float64 forward,
  `x_l2_common.fwd`). The categories partition {0, …, i}, so each row sums to Σ_j a2[i, j]; the acceptance check is
  |Σ_categories − 1| ≤ 1e-12 on every row.
- Reported per design seed (0, 1) on DIAGNOSTICS stream 8 docs 0 … 9,999, positions 1 … 62, by position class:
  clean 1–30 (I* = 30), clean 1–56 (I* = 56), clean > 56, late (FC_PREREG §1 late sets), and by N_c regime
  (0, 1, ≥ 2 matched keys) within clean 1–56. Descriptive only: no threshold, no GO language.
- Alternatives: defining leak by layer-1 attention weights (network-dependent, not a partition of keys); D'Angelo-style
  overlap-weighted partial match (needs a fitted scale, FC-A0 item 2).
- Output path follows the FC1 convention: results/explain/fc4-mass-s{seed}.json (the plan says results/fc4_mass.json).

### Author decisions 2026-12-25 (recorded under the author's name: WordsonRobert, repo owner)
Quoted from the author's message:
- "HA-005: approved. HA-008: option A."
- "HA-006: approved conditionally — first verify in a scratch copy that `allowNonModules = true` is a valid option for this
  Lake version, that LITE gates pass, and that log volume drops; report, then apply."
- "One-time authorisation: apply HA-005, HA-006 (after the test) and HA-008 exactly as specified in their entries and nothing
  else; record them as "applied under explicit author authorisation"; re-protect and refresh hashes."
- "HA-007 (FC7 audit = DECISION look 1): NOT yet. Prerequisites: (1) Give me a bundle + push commands; I push; you verify
  by fetching the public repo that the FC0 pre-registration commit and all FC work are public. Record the public commit SHA
  in AMENDMENTS before look 1. (2) I* decision:" (the message ends there: the I* decision is still open).
- "Help me get free external compute and u can use that for this".

### HA-008 option A, applied (agent-owned files)
- `analysis/fc6_einst.py` now writes `FC/T<s>/EDef.lean` (definitions of `D_s`, `E_s`; imports only `FC/EInst.lean` and the
  seed data modules, no certificate proofs) and `FC/T<s>/EInst.lean` (imports EDef; every theorem unchanged, same names).
- Check: `analysis/fc6_certs.sh 0 1` (EDef added to its compile list) recompiled ETab, GTab, EDef, EInst for both seeds;
  `fc5_s<s>`, `fc5m_s<s>`, `hyp<s>` and the table theorems keep the same statements and only the three standard axioms.
- EDef closure: 57 modules per seed (35 generic FC/X definition and lemma modules, 22 seed data modules), against about
  380 per seed with option B.
- HA-005 pin set under option A (49 files): `FC/EInst.lean` (the evaluator `Es`), `FC/W{0,1}.lean` (θ_s, V_s),
  `FC/T{0,1}/EDef.lean`, and the seed data modules EDef imports (`*Frames.lean`, `*_D.lean`). Not pinned by HA-005: the
  generic FC modules in the closure (e.g. `FC/EFwd.lean`, which defines `mkAtoms`). They are pinned when the X-REG closure
  is registered (apply_xreg.sh pins the challenge closure).

### CX3 design: N = 56 reuses the proved N = 30 tree (2026-12-25)
- What: `analysis/x_l2b_kmods56.py` writes only the modules N = 56 needs beyond the CX2 tree: `L2B/K56/As31..As56`,
  `L2B/K56/R31_*..R56_*` (same chunking and theorem shapes as `x_l2b_kmods.py`) and `L2B/K56/RS` (row summaries of rows
  1..56 in chunks of 2, because 56 is not a multiple of 3 and a 3-chunk would also check row 57). `L2B/Main56.lean`
  imports `L2B/Main.lean` (the N = 30 assembly: every K module and A8.Main) and proves
  `FiveAxioms.L2B.K56.a0_l2b_56 : X.L2Stmt L2B.D0.θ A8.D0.lam L2B.D0.dhat 56` the way Main proves `a0_l2b_30`.
- Why: the column, vertex, atom and QM checks do not depend on N, and the checks for positions ≤ 30 are unchanged, so the
  new work is 235 modules / 9,700 kernel theorems (about 31 CPU-h) instead of a full N = 56 tree (about 51 CPU-h, the X10
  estimate of 54). The N = 30 files are not touched (the generator writes a separate directory and namespace).
- Check of the code path at small cost: the same generator at N = 32 (`K32`, `Main32`, 19 modules), built locally.
- CI: `.github/workflows/l2b56-kernel.yml` (manual dispatch) re-checks the N = 30 tree, the K56 modules and the A8 kernel
  modules on 20 runners and assembles Main56, so the whole chain is CI-checked in one run. It is meant for the public CI
  repository of HA-010; runner oleans are untrusted, so the label is "CI-checked" until a gold run.
- FC_PREREG §1: I* = 56 only if `a0_l2b_56` is CI-checked before DECISION look 1 is drawn.
- Alternatives: regenerate the whole tree at N = 56 (about 20 CPU-h more, no gain); 3-row RS chunks with a row-57 check
  (depends on hint data the statement does not need).

## 2026-12-25: author decisions (recorded under the author's name)
- I* decision (b), quoted: "if the l2b56-kernel CI run CI-checks a0_l2b_56, look 1 uses I* = 56; if it fails, I* = 30. Write this rule and the outcome into the ledger/AMENDMENTS when the result arrives." The rule is recorded as AMENDMENTS FC-ISTAR-1; the outcome will be added there when the run finishes.
- Not written to results/decision_ledger.jsonl: that file holds DECISION draws, and its absence is the public "no sample drawn" marker (FC-PUBLIC-1). The ledger's first entry, made at look 1, will cite FC-ISTAR-1 and the I* value.
- The author authorised pinning the full dependency closure of E_s (HA-011); applied as AMENDMENTS FC-PIN-2 (27 files, manifest 345).
- The FC7 audit and look 1 stay on hold until the author says go.

### FC7 pre-look engineering (2026-12-25, before any look-1 draw)
- **What:**
  - FC7 generator fallback branch (`Es_of_none`).
  - Per-token split of `t_max` (`max'_image_congr`), with chunks interleaved light/heavy.
  - Look-k context source.
  - CI workflow fc7-audit (modes diag, look1; optional reuse of a same-commit prerequisite run).
  - DECISION script analysis/fc_look.py, with tests/test_fc_look.py.
- **Why:**
  - About 30% of stream-8 contexts have a fallback position in 1 … 56, where the old generator would crash.
  - The single `t_max` decision peaked at 14 GB at i ≥ 52; split per token, the peak is 7.1 GB, which fits 2 jobs on a
    16 GB runner.
- **Alternatives rejected:**
  - Restricting the audit to positions without fallback: it changes "all positions 1 … I*".
  - One job per runner: doubles the wall time.
  - Running locally: about 150 CPU-h on 4 cores, roughly 40 h.
- None of this touches E, dsl.py or any of the 345 pinned files. The readings are recorded in AMENDMENTS FC-LOOK1-PLAN.

### FC look 1: verdict and confirmation blocker (2026-12-26)
**DECISION look 1**
- GO on design seeds 0 and 1:
  - seed 0: coverage 0.9035, CP lower 0.8964;
  - seed 1: coverage 0.9123, CP lower 0.9055.
- 0 violations on both seeds. Fallback rates 0.87% and 0.68%.
- Source: results/fc-look1-s01.json, commit 50bbd7e.
- Attempt 1 was killed by the harness's 2-hour background limit. It was rerun on identical code and samples, and the rerun is logged in the ledger.

**Seeds 2–4 confirmation**
- Started per FC_PREREG §5. The seed-2 draw was ledgered.
- Stopped before any E: FC/W2–W4.lean were never generated, because FC6 covered seeds 0 and 1 only.
- What was not done: I did not generate them under the look rules, because they are new mirror inputs.
- Pending: the author's decision.

**DIAGNOSTICS:** none recorded for look 1.

### FC-AMEND-FR: author decision on seeds 3 and 4 (2026-12-26)
**Author decision, verbatim:**

> Decision 1: Option B, with these guardrails. Log this verbatim in AMENDMENTS and DECISIONS before changing any code.
>
> 1. One fix only: in fiveax/fc/dsl_tables.py, enclose r in a rigorous interval exactly the way the other five tables do. No other procedure change. The AMENDMENTS entry must include the full diff and what had been seen when the fix was decided: look-1 results for seeds 0 and 1, seed 2's drawn sample (no E computed), the Fr self-check failures on seeds 3 and 4, and that seeds 3 and 4 have not been drawn.
> 2. Show it only widens: on all five seeds, every new Fr radius ≥ the old one, and new E ≥ old E on every pair where both exist (diagnostic and look-1). If this fails anywhere, stop and report.
> 3. Re-run the generator self-check on all five seeds with the fixed code, and report the worst entry vs radius for every table, before drawing seeds 3 and 4.
> 4. Seeds 0 and 1: regenerate T0/T1, re-run their Lean table checks, re-prove fc5_s0/fc5_s1 (standard axioms only), and re-pin the changed files with a hash refresh. Recompute look-1 E on the same, already-drawn samples at the same α. This is a re-evaluation of look 1 under the amendment, not a new look. Report old vs new coverage, CP bound, violations and fallback rate side by side.
> 5. Then run seeds 2–4 with the fixed procedure: seed 2 on its already-drawn sample, seeds 3 and 4 drawn exactly as pre-registered.
> 6. The fix is final. If the fixed procedure still fails to produce a valid certificate for any seed (self-check or Lean table check), that seed counts as a confirmation failure, with no second fix. Infrastructure failures (timeouts, OOM) are not procedure failures; rerun those.
> 7. For the paper, report both readings: strict (procedure as originally frozen, giving B4, blocked by this bug) and amended, with the full diagnosis.
>
> Decision 2: agreed, don't evaluate seed 2 until the fix is in.
>
> CI: let the current diag run finish as a test of the CI setup. Then give me the plan for regenerating and kernel-checking T0–T4 with the split workflow, and the new diag/look1 dispatch on the new tables.

- **Why (author):** option B of the options I presented: the rounding of r is a soundness bug in table construction; the fix can only enlarge E; one procedure for all five seeds.
- **Alternatives presented and not chosen:** A (count seeds 3 and 4 as failed, B4), C (fix only the confirmation seeds), D (report them as not certified, without B4).
- **Full record:** AMENDMENTS FC-AMEND-FR.
