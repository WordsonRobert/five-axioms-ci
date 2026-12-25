# Round 3 results: S decomposition at the centre, and V8/V9 on the development split

Calibration centre (K=8, T=64, α=4, 16 384 docs), attention-only, 5 seeds per cell, AdamW, 1 024 stream-5 evaluation documents shared by all cells.
Convergence: round-3 rule (|NLL(s) − NLL(0.8 s)| < 0.001 on 256 monitoring docs, checked every 500 steps from step 5 000).
Steps at convergence: shared [6000, 5000, 7000, 5000, 6500], independent [5000, 6500, 5500, 6500, 5500]. No run hit the 30 000 cap.
The shared-data step-3000 checkpoints are bitwise identical to the D0 runs.

## 1. Decomposition of S(Bayes)
| Cell | S(Bayes) (95% CI) | ½E H²(seed, seed) | eval NLL |
|---|---|---|---|
| shared/3000 | 0.00536 (0.00510 to 0.00562) | 0.00208 | 1.6154 |
| shared/conv | 0.00505 (0.00492 to 0.00519) | 0.00157 | 1.6125 |
| indep/3000 | 0.00519 (0.00503 to 0.00535) | 0.00220 | 1.6149 |
| indep/conv | 0.00474 (0.00455 to 0.00493) | 0.00200 | 1.6130 |
| Bayes predictor | – | – | 1.5851 |

| Component | Order A: shared data first | share of total | Order B: under-training first |
|---|---|---|---|
| total = S(shared, 3000) | 0.00536 (0.00510 to 0.00562) | 100% | |
| shared data | 0.00016 (-0.00010 to 0.00043) | 3% | 0.00031 (0.00013 to 0.00049) |
| under-training | 0.00045 (0.00025 to 0.00065) | 8% | 0.00030 (0.00006 to 0.00055) |
| residual (architecture/optimiser) = S(indep, converged) | 0.00474 (0.00455 to 0.00493) | 89% | same |
| interaction | -0.00014 (-0.00046 to 0.00017) | | |

Reading: **about 89% of the departure from Bayes survives independent data and convergence.** Under-training is 6–8% (CI excludes 0).
The shared-data part is 3–6%; its CI includes 0 in order A and excludes 0 in order B. This shared-data component is the target of H4.
The models' eval NLL at convergence is 0.028 nats above Bayes.

## 2. V8 and V9 on the development split (α = 6)
Fitted on the centre (independent data, converged), frozen, then scored on dev (5 seeds, same protocol). V7 is shown for context only.
| Variant | Fitted λ, c, γ | S (95% CI) | **E (95% CI)** | H²(variant, Bayes) |
|---|---|---|---|---|
| V8 | 1e-06, 4, 1 | 0.00483 (0.00451 to 0.00515) | -0.501 (-0.606 to -0.396) | 0.00631 |
| V9 | 1e-06, 4, 0.99 | 0.00496 (0.00463 to 0.00530) | -0.544 (-0.651 to -0.437) | 0.00646 |
| V7 (context, not a candidate) | 0.001, 8, 1 | 0.00298 (0.00288 to 0.00309) | +0.072 (+0.053 to +0.090) | 0.00025 |
| Bayes | – | 0.00322 (0.00310 to 0.00333) | 0 | 0 |

Selected by dev E between V8 and V9: **V8**, E = -0.501 (-0.606 to -0.396).
e_min rule: half the dev 95% CI lower bound = -0.303. Dev E < 0.10, so **under your rule the departure headline is not registered**; the alternative plan is drafted (prereg/PLAN.md).

## 3. The alternative headline's first clause is not supported either, as trained now
"At convergence the transformer equals the Bayes predictor up to seed noise": with independent data and the convergence rule, S(Bayes) = 0.00474 (0.00455 to 0.00493),
2.4× the seed-noise term (0.00200), and eval NLL is 0.028 nats above Bayes. On the dev split S(Bayes) = 0.00322 (0.00310 to 0.00333).
So "equals Bayes up to seed noise" fails at both conditions unless it is stated with a margin. prereg/PLAN.md proposes the margin form for you to decide.

Theory variants tried so far: **10** (V0–V9).
