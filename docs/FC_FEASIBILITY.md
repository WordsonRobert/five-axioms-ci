# FC plan ("Output-level certification after X9"): feasibility review. NOT STARTED

Status: review only, written at the author's request ("look into applying this md next but don't start it yet").
- No FC label has been pre-registered, no FC computation has been run, and no stream has been touched.
- Everything below comes from reading the plan against results already in the repo.

## 1. What the plan asks for (one paragraph)
Replace L2-C's "constant ε per φ-cell" (killed by X9) with a pointwise kernel theorem `∀ c i, |net − M| ≤ E(c,i)`.
- E is an explicit function of certified atom-keyed scalar tables (A8 λ, L2-B score intervals, new value/readout tables, LN σ bounds), with O(T²) scalar work per context and no d_model operations.
- Soundness of E is one symbolic Lean proof. The kernel only certifies the tables.
- Coverage (E ≤ 0.5 on ≥ 80% of clean A0 pairs) is statistical: a fresh decision stream, Clopper–Pearson, α-spending over at most 3 looks.
- Corollaries cover margins, underweighting vs Bayes, KL, and a failure-set bound. Seeds 2–4 confirm with the procedure frozen.

## 2. Fit with what exists

| Plan component | In the repo | Gap |
|---|---|---|
| A8 λ-table, all contexts | Kernel-checked, 5/5 seeds; Comparator registration pending (A8 is in X-REG's deferred part) | none |
| L2-B score intervals | `a0_l2b_30`: kernel run in progress (50/345 local; GitHub Actions run pending) | **only query positions i ≤ 30**; i ≤ 56 is BLOCKED(cost), about 54 CPU-h |
| LN bounds (Cauchy–Schwarz σ, perturbation) | `ln0_perturb`, `logit_ln_perturb`, `invSqrt_enclose`, L2B σ machinery | per-context σ_f lower bound table is new |
| Softmax transfer lemmas | `softmax_logratio_le`, `kl_le_of_logit_close`, `softmax_l1_osc`, `mix_dev`, `hellinger_transfer(_avg)` (Comparator-accepted 2026-12-24) | Vertex-Softmax row enclosure: new proof |
| Value / readout tables | none | new kernel tables (plan guesses 1–3 CPU-h; unmeasured here) |
| Symbolic soundness of E | pieces only (`l1_leak_sound`, `l2b_sound`) | **main new Lean work** (critical path, as the plan says) |
| Diagnostics harness | D1–D6, adversarial hill-climb, oracle scripts (stream 8) | FC1 is a small extension |
| Fresh decision stream | stream 7 spent by X9 (agree with plan) | new seed committed at FC0 |

## 3. Corrections to the plan's assumptions
1. **L2-B cost.** The plan estimates 1–5 CPU-h. The measured cost is about 17 CPU-h for N = 30 and about 54 CPU-h for N = 56 (X10; the earlier 2.8 CPU-h figure was retracted). Any E for positions i > 30 has no certified score intervals unless L2-B is extended. That needs an amendment to the 30 CPU-h abort rule (author's call), and either the cloud runners or a bigger machine.
2. **Intervals alone are near-vacuous.**
   - L2-B per-pair half-widths have median 1.10 (budget run, 1.65·10⁷ pairs; X9 quotes 1.37 at cell level), so a score box spans a factor of about e^{2.2} ≈ 9 in attention weight.
   - Vertex-Softmax is optimal *given intervals*, so R0 built from L2-B boxes alone will almost surely fail FC2.
   - The plan already points at coupling. The repo data show *which* coupling matters (item 4).
3. **The ceiling looks good but is unmeasured as a CDF.** Random-context logit error has mean 0.097–0.104 and median 0.080–0.088 on all 5 seeds (D1, `l2-d1-s*.json`), consistent with the plan's 0.10–0.12. P[err ≤ 0.5] is not in any results file yet: that is FC1(a). Adversarial error reaches 2.3–3.0, so the tail is real.
4. **Comparator on every theorem.** The plan requires this, but registration edits protected files and only the author can apply it, as with X-REG. Each new FC theorem needs an X-REG-style request and a human apply.

## 4. Levers specific to this model (from existing results, all hypotheses until FC2 measures them)
- **Row-common-mode cancellation.**
  - The L2-B budget found the pair bound is driven mainly by the *query* position's own λ, not by the matched keys'.
  - The Q term (query leak, L2B_DESIGN: ⟨w_Q, n(κ_i + r_i) − n̄_i⟩) shares the query perturbation across all keys of a row, and softmax ignores row-constant shifts.
  - So a row-coupled enclosure that bounds only *score differences* between keys could remove much of the slack that per-pair boxes keep. The plan does not list this, and it may be cheaper than Dinkelbach. FC2 should report how the slack splits into row-common vs key-specific parts.
- **Structural read-off error is deterministic per atom pair.**
  - X9/D2–D3 say the failing cells are dominated by layer-2 read-off error (75–79% of random error), not by the layer-1 leak (11–22%).
  - Inside E that term is a table lookup, exact up to rounding, not a bound. Per-cell constants could not exploit this; E can.
  - Bounding is needed only for the leak-induced part. This is the main reason E should beat X9's 16.3% ceiling.
- **Context-specific leak destinations.** The plan's step 1: the leaked layer-1 mass lands on known tokens, so the residual lies in the hull of the actual previous tokens' vectors rather than all 8. The gain is modest when contexts are long and diverse.

## 5. Decisions the author must make before FC0 (pre-registration)
1. **Position scope.** Certify only i ≤ 30 (what L2-B gives), or amend and extend L2-B to i ≤ 56 (about 54 CPU-h)?
2. **Compute and privacy.** The author has now asked for everything to stay local and private. The 80-core GitHub route needs a public repo, so FC kernel work would run on this 4-core, 13.7 GB box (about 10× slower wall-clock) unless a private machine is provided.
3. **Effort cap for B2** (Lean soundness proof of E). The plan leaves it open; it needs a number, for example in iterations or days.
4. **Comparator.** Accept "Lean kernel + agent axiom audit, Comparator after human X-REG apply" as the working rule for FC theorems.
5. **Rungs and labels.** Accept the plan's R0–R3, M′₁–M′₃ (read-off only), α = 0.01/0.015/0.025, K = 3, and B1–B5 as written, or edit them.

## 6. If authorised: first steps and rough cost (estimates, unmeasured)
| Step | What | Cost (this box) |
|---|---|---|
| FC0 | Pre-register (statements, E complexity cap, rungs, α, B1–B5, fresh-seed rule); commit before any FC number | documents only |
| FC1 | DIAGNOSTICS (stream 8) only: true-error CDF per seed, in-cell adversarial sup, heterogeneity trees | ~hours, reuses D1–D6 code |
| FC2 | Float + outward-rounded twin of E, with the slack split (row-common, key-specific, LN, readout), soundness vs exact rationals | days of code, ~hours CPU |
| FC4–FC5 | Lean soundness of E + new value/readout tables | the critical path; weeks-scale proof work; tables unmeasured |
| FC6, FC9 | Decision looks, confirmation, 200-context kernel audits per seed | a few CPU-h per seed |

If FC1(a) shows a ceiling below 0.85, R0/R1 are NO-GO before any proof work (plan's B1), and FC3 (the M′ ladder) is the next step.

## 7. Agent's own estimate
- Soundness theorem: plausible, with the risk entirely in proof engineering.
- Coverage ≥ 80% with plain M: uncertain. It hinges on whether the leak-induced slack is mostly row-common (item 4). No number is quoted until FC1/FC2.
- Restricting to i ≤ 30 also changes what "≥ 80% of clean pairs" means: it is measured over positions 1–30 only.
