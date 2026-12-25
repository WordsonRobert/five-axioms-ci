# D0: where the transformer departs from Bayes, and whether the theory explains it

Calibration centre only: K=8, T=64, α=4, 16 384 training docs, attention-only, 5 seeds (same data, different seeds), AdamW.
Evaluation: 1 024 fresh documents from stream 5. The held-out grid was not touched.
Metric (author's B3): S(t) = E H²(model, t) − ½ E H²(seed_a, seed_b), and E = 1 − S(theory)/S(Bayes).
CIs: document bootstrap plus delete-one-seed jackknife (seeds are not resampled; a repeated seed has distance 0 to itself).
Scripts: `analysis/d0*.py`. Numbers: `results/calibration/d0*.json`. Variants: `state/THEORY_VARIANTS.md`.

## Summary
1. The departure is real: S(Bayes) = 0.0054 (0.0051–0.0056), 2.6× the seed-noise term ½E H²(seed, seed) = 0.0021.
2. **D0a.** The departure grows with the in-context count N_c(s). Contexts with N ≥ 8 are 24% of contexts and carry 41% of S. A smaller bump sits at N = 0 (12% of contexts, 10% of S). Once N is controlled for, state frequency adds nothing. **Fact frequency cannot be measured at the centre, which has no facts.**
3. **D0b.** The models give in-context counts *less* weight than Bayes as N grows (all 5 seeds, N ≥ 5): underconfident at large N, as T1.4 says. **Overconfidence at small N was not detected.** The apparent small-N overconfidence of single seeds is mostly seed noise; it shrinks in the seed mean and vanishes on the top in-context successor.
4. **D0c.** No theory variant explains any of the departure. The best one (V7) reproduces the Bayes predictor almost exactly: E = +0.002 (−0.007 to +0.012). Every other variant is worse than Bayes (E < 0).
5. **Ceiling.** Even a correction fitted *to the network's own outputs*, using a free in-context weight per N, explains only 17–18%. Free regressions on recency, the in-context unigram and a full bigram offset reach 21%. About 80% of the shared departure is not a function of any count feature tried.
6. Theory variants tried so far: **8** (V0–V7; V7 was added after V0–V6 were scored). Not counted, because they are not theories: 3 ceiling fits and 5 exploratory regressions, all labelled.

## D0a: where the Bayes gap lives
| N_c(s) | share of contexts | S per context | share of S |
|---|---|---|---|
| 0 | 0.123 | 0.0044 | 0.102 |
| 1 | 0.119 | 0.0033 | 0.073 |
| 2 | 0.112 | 0.0030 | 0.063 |
| 3–4 | 0.196 | 0.0036 | 0.133 |
| 5–7 | 0.216 | 0.0055 | 0.223 |
| 8–12 | 0.174 | 0.0083 | 0.269 |
| 13–20 | 0.055 | 0.0118 | 0.122 |
| ≥ 21 | 0.006 | 0.0145 | 0.015 |

By state, S per context rises from 0.0047 (rarest state) to 0.0060 (most frequent state). Within one N bin, the states are flat (table in `d0ab.json`), so the state effect runs through N.
By position: S is 0.0082 at t = 0 (no context), lowest around t = 8–16 (0.0032), and rises again late (N rises with t).

## D0b: signed shape (T1.4)
w = how much weight the prediction gives the in-context frequencies (projection of p − Q[s] on ĥ − Q[s]); Bayes: N/(N+α).
| N | w seed mean (95% CI) | w Bayes | ratio | seeds above Bayes |
|---|---|---|---|---|
| 1 | 0.204 (0.192–0.216) | 0.200 | 1.02 | 3/5 |
| 2 | 0.333 (0.318–0.348) | 0.333 | 1.00 | 2/5 |
| 3–4 | 0.446 (0.431–0.461) | 0.460 | 0.97 | 1/5 |
| 5–7 | 0.556 (0.540–0.572) | 0.592 | 0.94 | 0/5 |
| 8–12 | 0.647 (0.631–0.662) | 0.701 | 0.92 | 0/5 |
| 13–20 | 0.715 (0.697–0.734) | 0.788 | 0.91 | 0/5 |
| ≥ 21 | 0.800 (0.769–0.831) | 0.867 | 0.92 | 0/5 |

Probability of the most frequent in-context successor, seed mean minus p*: +0.003 (−0.007 to +0.013) at N = 1, and −0.010 (−0.015 to −0.005) at N = 13–20.
Verdict: the large-N half of T1.4 holds; the small-N half is not detected (the point estimate at N = 1 is on the predicted side, but not significant). The data fit a crossing N* ≤ 2 at most. T1.4 stays on hold, as you decided.

## D0c: S for each theory variant (fit: docs 0–511; report: docs 512–1023)
| # | Dictionary beyond bias + last token | Penalty | Selected λ, α_eff | S | E (95% CI) |
|---|---|---|---|---|---|
| V1 | linear ĥ | Frobenius | 1e-4 | 0.0140 | −1.59 (−1.79 to −1.39) |
| V2 | linear ĥ | nuclear | 1e-4 | 0.0140 | −1.59 (−1.79 to −1.39) |
| V3 | LayerNorm(ĥ) | Frobenius | 1e-5 | 0.0104 | −0.93 (−1.06 to −0.79) |
| V4 | LayerNorm(ĥ) | nuclear | 1e-4 | 0.0104 | −0.92 (−1.06 to −0.79) |
| V0/V5 | log sinkSmooth, e = 1/V | Frobenius | 1e-4, 8 | 0.0089 | −0.65 (−0.76 to −0.55) |
| V6 | log sinkSmooth, e = 1/V | nuclear | 1e-3, 8 | 0.0089 | −0.66 (−0.76 to −0.55) |
| V7 (post hoc) | log sinkSmooth, e = Q̂[s] | Frobenius | 1e-4, 4 | 0.0054 | **+0.002 (−0.007 to +0.012)** |
| ceiling | free w(N), prior Q (fitted to model output) | – | – | 0.0045 | +0.17 (+0.15 to +0.19) |
| ceiling | free w(N), prior = model's N = 0 output | – | – | 0.0044 | +0.18 (+0.15 to +0.21) |

- **Nuclear vs Frobenius:** no difference, because the selected λ is small enough that the penalty barely binds. Larger λ is worse under both penalties (full paths in the JSON files). The factored form (L2 on A, B with W = AB) was solved and its convex optimality checked by the prox-gradient residual (≤ 1.3e-7).
- **Fitting on all 16 384 training docs (P1)** changes little: V1 −1.52, V5 −0.61. The theory's own fitting noise does not explain the result.
- **V7 sits on Bayes:** H²(V7, Bayes) = 0.0001. With e = Q̂[s], log p̂* is in the dictionary (T1.5), so at small λ the readout simply *is* the Bayes predictor. Bayes computed from the training-set bigram table instead of the true Q is slightly worse (E = −0.03): the models track the true Q, not the training sample's bigrams.
- The variants with uniform e, linear ĥ or LN(ĥ) move away from Bayes in directions the network does not take. For example, linear ĥ gives in-context weight 0.48 at N = 1 and 0.41 at N ≥ 13; the network gives 0.20 and 0.73.

## What this means for the headline
"The theory explains the transformer's systematic departure from Bayes": at the centre the current theory explains ≈ 0% of it. A theory that only reweights in-context counts by N could reach about 18%, so any e_min above about 0.2 cannot pass even in principle with this feature family.
Two things to settle before registering:
1. **What the seeds share.** All 5 seeds trained on the same 16 384 documents, so S includes departures caused by that particular sample. Seeds with independent data draws would split S into a data part and an architecture/optimiser part. 5 extra CPU runs, about 5 minutes. Not run: D0 was limited to the existing centre runs.
2. **Convergence.** The models were trained for 3 000 AdamW steps; eval NLL is 1.636 against 1.608 for Bayes. Some of the departure may be under-training rather than a stable bias. A longer run at the centre would show whether S shrinks.
