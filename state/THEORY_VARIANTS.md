# Theory variants tried (the paper reports this count)
A variant = dictionary x penalty. Scalars fitted within a variant are listed. Declared BEFORE scoring.

| # | Declared | Dictionary beyond bias + last token | Penalty | Fitted scalars |
|---|---|---|---|---|
| V0 | E6, first calibration | log sinkSmooth | Frobenius | lambda, alpha_eff (fitted by JS) |
| V1 | D0c | linear hhat | Frobenius | lambda |
| V2 | D0c | linear hhat | nuclear | lambda |
| V3 | D0c | LayerNorm(hhat) | Frobenius | lambda |
| V4 | D0c | LayerNorm(hhat) | nuclear | lambda |
| V5 | D0c | log sinkSmooth | Frobenius | lambda, alpha_eff (V0's form, refitted by S) |
| V6 | D0c | log sinkSmooth | nuclear | lambda, alpha_eff |

LayerNorm(hhat) = (hhat - mean) / sqrt(var + 1e-5) over the chain vocabulary; zero when N_c(s) = 0.
Fit: minimise S on 512 centre documents from stream 5. Report: S on the next 512. (Changed from 32/32 before any scoring.)
Grids: lambda in {1e-6,...,1e-2} by decades; alpha_eff in {1,2,4,8,16}.

## Added after V0-V6 were scored (post hoc; marked as such in the paper)
| # | Why | Dictionary | Penalty | Fitted |
|---|---|---|---|---|
| V7 | The runbook's sinkSmooth has an undefined `e`. V0-V6 used e = uniform 1/V. With e = Q[s] (the training bigram row), log sinkSmooth = log p̂* is in the dictionary (T1.5). | log sinkSmooth, e = Q̂[s] | Frobenius | lambda, alpha_eff |
| P1 | Protocol check, not a variant: V1, V5, V7 refitted on all 16 384 training docs (the models' data) instead of 1 024, so theory fit noise is not counted as systematic error. CPU limit: V5 only at its selected alpha 8, V7 at alpha 4 and 16, lambda in {1e-4, 1e-5}. |

## Declared by the author, round 3 (BEFORE scoring). Scored on the development split only.
| # | Dictionary beyond bias + last token | Penalty | Fitted (centre only) |
|---|---|---|---|
| V8 | sink-smoothed frequency f(s,y) = (N(s,y) + c·Q̂(s,y))/(N(s) + c), entering the logits linearly (no log) | Frobenius | λ, c |
| V9 | V8 with exponentially recency-weighted counts: a transition j→j+1 counts γ^(t−1−j) at position t | Frobenius | λ, c, γ |

Protocol (AGENT-DECIDED, fixed before scoring): fit on the calibration centre under the registration protocol (5 seeds, independent data,
round-3 convergence rule) by minimising S on 512 stream-5 documents. The readout is fitted on 2 048 generator documents (stream 2) of the
condition; Q̂ is their bigram table. Score on the development split (α = 6, same protocol, 5 seeds) on 1 024 stream-5 documents:
E = 1 − S(variant)/S(Bayes), with CI from document bootstrap plus delete-one-seed jackknife. The fitted scalars are frozen for the dev
score. Grids: λ ∈ {1e-2, …, 1e-6}, c ∈ {1, 2, 4, 8, 16}, γ ∈ {0.8, 0.9, 0.95, 0.98, 0.99}.
For context only (not candidates): Bayes and V7 are also reported on the dev split.

## Scores (docs/R3_REPORT.md)
| # | centre in-sample E | dev E (95% CI) |
|---|---|---|
| V8 | −0.40 | −0.50 (−0.61 to −0.40) |
| V9 | −0.45 | −0.54 (−0.65 to −0.44) |
| V7 (context) | +0.06 | +0.07 (+0.05 to +0.09) |
Count: 10 variants (V0–V9).
