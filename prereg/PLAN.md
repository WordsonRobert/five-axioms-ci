# Pre-registration plan: REDRAFT 3, alternative headline (author round 3, rule 3). PROPOSED, not registered; no freeze, no tags

## Headline (author's wording)
"At convergence the transformer equals the Bayes predictor up to seed noise (T1.5, V7); the theory predicts per-document effects (H4)
and phase timing (H5–H9)."

**Calibration evidence against the first clause, as worded:** with independent data and the convergence rule, S(Bayes) = 0.0047
(0.0046–0.0049) at the centre, 2.4× the seed-noise term, and S(Bayes) = 0.0032 (0.0031–0.0033) on the dev split (docs/R3_REPORT.md).
"Up to seed noise" fails unless it carries a margin. Proposed (AGENT-DECIDED, conservative; author to set the number):
**H1–H3: S(Bayes) ≤ m_bayes per architecture**, with m_bayes stated in units of the seed-noise term ½E H²(seed, seed), and an upper
CI bound below m_bayes. The calibration value is 2.4× (centre) and about 1.6× (dev). An honest margin would be ≥ 3×; it is your call.

## Registration protocol (author round 3)
- Independent training data per seed; train to the pre-registered rule |NLL(s) − NLL(0.8 s)| < 0.001 (monitoring stream, every 500
  steps, from step 5 000, cap 30 000).
- Conditions: `GRID.yaml` (one factor at a time around the centre; the centre and dev_alpha_6 are never test conditions).
- Seeds 100–109; architectures attn-only, attn+MLP, 4-layer GPT.
- Metric: H², S(t) = E H²(model, t) − ½E H²(seed_a, seed_b); CI from a 10 000-draw document bootstrap plus delete-one-seed jackknife.

## Hypotheses (one Holm family, α = 0.05)
| H | Claim | Test |
|---|---|---|
| H1–H3 | S(Bayes) ≤ m_bayes (in seed-noise units), per architecture | upper 95% CI bound < m_bayes |
| H4 | Network leave-one-out changes follow the readout predictions. Target: the shared-data component of S (3–6% of S at the centre, docs/R3_REPORT.md) | Spearman ρ > 0 (one-sided) and a calibration slope whose 95% CI contains 1. Coverage and tightness are secondary |
| H5–H8 | Timing (SGD arm, no momentum): t₂/t₁ → g₁/g₂ and (t₂ − t₁)/t₁ → g₁/g₂ − 1 (T3.5, accumulated gain), dose–response in α, K, T, σ₀ | slope CI excludes 0 with the predicted sign; ratio error reported |
| H9 | Stage-order reversals where accumulated gains predict them (small α, long T) | sign test per condition, Holm |
| — | E = 1 − S(V8)/S(Bayes), R | secondary, reported only |
| H12 | Energy-distance test of the LOO change distribution | outside the Holm family; a small p rejects |

H10/H11 are dropped from this registration (author round 3); they go to prereg-v2.

## Variants
Ten tried (V0–V9, state/THEORY_VARIANTS.md). Departure variant by dev E: V8, E = −0.50 (−0.61 to −0.40), so it is not registered.
e_min under the rule would be −0.30; not used.

## Decisions for the author
1. m_bayes for H1–H3 (or a different first clause).
2. Whether V7's dev E = +0.07 (0.05–0.09), from an undeclared-for-dev variant, changes anything. Under the rule it does not (< 0.10).
