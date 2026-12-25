# Pre-registration plan, departure headline: NOT REGISTERED (dev E < 0.10 under the author's round-3 rule; see docs/R3_REPORT.md). Kept for the record.

Becomes binding only after the author signs, `make freeze` runs, and the tags `plan-frozen` and `prereg-v1` exist.
Until then `fiveax.run` refuses held-out splits.

## Headline (author)
The theory explains the transformer's systematic departure from the Bayes-optimal predictor, out of sample, pre-registered.
**D0 status:** at the calibration centre the current theory explains about 0% of that departure (docs/D0_REPORT.md).
Registering now means pre-registering a likely failure. See the decisions at the end.

## Design
- Conditions: `GRID.yaml`, one factor at a time around the centre (16 384 docs). The centre is calibration only.
  The development split (`dev_alpha_6`, `dev_facts`) is for theory revision; the held-out `test` grid stays sealed.
- Architectures: attn-only, attn+MLP, 4-layer GPT. Seeds: 100–109 per condition and architecture.
- Fitted scalars: λ_eff, α_eff on the centre only (5 seeds), by minimising S on fit documents (`frozen_params.yaml`, to be refitted for the signed variant).
- Trainer: L2 inside the loss (coupled), so its strength is a known input; AdamW for H1–H4, SGD without momentum for timing.
- Evaluation documents: a stream that no training run reads, the same for every seed.

## Primary metric
H²(p, q) = ½‖√p − √q‖². Systematic error S(t) = E H²(model, t) − ½ E H²(seed_a, seed_b).
S(t) = ½‖E√p_model − √t‖² − tr Cov(√p_model)/(2n) is an exact bias–variance identity in the √p embedding; per context the estimator is unbiased.
Reported for the theory, the Bayes formula, and the Wurgaft et al. baseline (E17).
CI: document bootstrap (B = 10 000) plus delete-one-seed jackknife variance. Seeds are not resampled with replacement, because a repeated seed has distance 0 to itself and biases S downward.

## Hypotheses
Holm family (α = 0.05): H1–H4 and H5–H9 (H10–H11 join once they have predictions).

| H | Claim | Test |
|---|---|---|
| H1–H3 | Explained fraction E = 1 − S(theory)/S(Bayes) ≥ e_min, per architecture | point estimate ≥ e_min **and** 95% CI lower bound > 0. e_min: **author, after D0** |
| H4 | Network leave-one-out changes follow the predicted readout changes | Spearman ρ > 0 (one-sided), and a calibration slope whose 95% CI contains 1. Coverage and tightness are secondary |
| H5–H8 | Escape-time ratios respond to α, K, T, σ₀ with the predicted sign (SGD arm only) | bootstrap CI of the slope excludes 0 with the predicted sign. AdamW timing is exploratory |
| H9 | Stage-order reversal: where recomputed gains rank the in-context feature above the bigram feature (small α, long T), the in-context plateau ends first (SGD arm) | sign test across seeds per condition; Holm across conditions |
| H10 | ICL/memorisation boundary within `boundary_factor` of T4.1 | needs T4.1b closed forms first |
| H11 | Memorisation lower bound never violated | needs T5.1 |
| — | R = JS(model, theory)/JS(seed, seed) | secondary, reported only |
| H12 | Energy-distance test of the leave-one-out change distribution | outside the Holm family. A small p rejects the theory; not rejecting is not support |

## Empirical independence (T6.2 companion)
| Drop | Prediction that changes |
|---|---|
| A1 (finite dictionary) | No readout prediction at all; S(theory) undefined, and H1–H4 cannot be stated |
| A2 (plateau optimality) | Plateau outputs are no longer the λ-regularised minimiser; H1–H3 predictions change, and the T2.3 certificate check on plateau windows fails |
| A3 (greedy order, timing) | No order or timing: H5–H9 lose their predictions |
| A4 (readout-only deletion) | Leave-one-out changes are no longer predicted by the readout certificate: H4 has no prediction |
| A0 (data generator) | p* and the feature definitions change; every prediction changes |

## Author decisions needed before registering
1. **e_min.** D0: current theory E ≈ 0 (best variant +0.002). Ceiling for count-reweighting theories ≈ 0.18–0.21.
2. **Which theory variant to register.** 8 tried so far, all at E ≤ 0. Revising it on the development split is allowed.
3. **Independent data per seed or shared data.** This changes what S measures (D0_REPORT, point 1).
4. **Training length at the centre.** It may decide how much of S is under-training (D0_REPORT, point 2).
5. **H10/H11:** register later, or drop from this registration.
