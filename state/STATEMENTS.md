# Statements: hypotheses and why each is needed

The first table covers `lean/Challenge.lean` (27 statements, frozen B1, judged by Comparator). The second covers `lean/WIP/Challenge2.lean` (16, round 4, checked
verbatim by `FiveAxioms/Round4Check.lean`). Shared hypotheses:
- `hw : 0 ≤ w`: convexity of the weighted objective.
- targets are probability vectors (`h0`, `h1`): cross-entropy ≥ 0, gauge invariance.
- `Nonempty κ`: softmax and lse are defined.

## Challenge.lean (B1)
| Statement | Hypotheses beyond the shared ones | Why needed |
|---|---|---|
| T1.1 plateau_unique | λ > 0 | strong convexity; at λ = 0 the minimiser need not exist or be unique (gauge) |
| T1.2 moment_projection | λ ≥ 0 | convexity gives first-order condition ⇔ minimum |
| T1.5 mlp_log_feature / prob_feature_fails | p > 0, Σp = 1 | log p must be defined; the counterexample shows linear-in-p features fail |
| T2.1 representer_any_iterate | λ ≠ 0 | division by λ |
| T2.2 logit_decomposition | λ > 0 | bound divides by λ |
| T2.3 iterate_certificate | λ > 0, Wopt a minimiser | λ-strong convexity |
| T2.4 certified_removal_mean/masked | λ > 0; for the mean version, d smaller than the dataset | strong convexity; non-empty remainder |
| T2.6 exact_loo_ridge | A and A − DᵀD invertible | Sherman–Morrison–Woodbury |
| T3.1 linear_escape_time | τ > 0, g > 0 | exact exponential growth |
| T3.2 perturbed_escape_bounds (sharp) | ε ≥ 0, εθ < g, trajectory in (0, θ] | logistic sandwich; gap needed for growth |
| T3.3 discrete_escape, discrete_escape_sharp | η > 0, ε ≥ 0, σ ≤ θ, first-passage form | discrete sandwich; σ ≤ θ makes n ≥ 0 meaningful |
| T3.4 timing_ratio_limit | bounded escape errors, positive gains | ratio limit as σ → 0 |
| T3.5 accumulated_gain_ratios | A3, constant gains g > 0, esc 0 = 0, f₁ then f₂ | H5–H9 ratios; constant gains make Γ linear in time |
| T4.1 icl_vs_memo_boundary (lemma) | F_mem − F_icl strictly increasing, sign change | threshold existence |
| T4.1b icl_mem_threshold (lemma) | Δ ≥ 0, c ≥ 0, λ > 0, u_m ≥ κ₀ > 0 | gives explicit M*; κ₀ > 0 forces eventual sign change |
| T1.5b representable_exact/rate/limit | a representable target W₀; for the rate, weights w_i > 0 on the coordinate | Hellinger bound on excess CE |
| T6.2 independence_A1–A4 (lemma) | none (existence of counter-models) | each axiom is not implied by the others |
| T7.1 breakdown_bound | λ > 0 | logit error ≤ certificate · ‖φ‖ / λ |
| a2_of_certificate | λ > 0, gradient certificate | A2 checkable from data |

## Challenge2.lean (round 4)
| Statement | Hypotheses | Why needed |
|---|---|---|
| L11 lse_hessian_lipschitz | ℓ^∞ bound c on z − z′ | constant 6 = 1 (diagonal) + 2 (product rule) times the softmax ℓ¹-Lipschitz constant 2 (L10) |
| T1.2b gauge_fixed_unique | λ = 0; `hnd`: weighted features span ℝ^ρ; both minimisers gauge-fixed (zero column sums) | without the gauge, W + 1⊗v is also a minimiser; without `hnd`, directions orthogonal to all features are free |
| T1.3 lambda_to_zero | Σ target = 1 (gauge invariance, so ridge minimisers are gauge-fixed); `hnd`; a gauge-fixed λ = 0 minimiser W₀ exists | with one-hot targets no λ = 0 minimiser exists (weights diverge); existence is assumed, not proved |
| T1.4 bounded_dictionary_underconfident | K ≥ 2; ‖φ(N)‖ ≤ B for all N; α > 0; 0 ≤ Q < 1 | B uniform in N is the key: the logits stay bounded, so q < 1 is bounded away from 1 while p* → 1. Fails for V7 (unbounded log feature), correctly |
| T2.5 two_sided_removal_interval | μ > 0 coercive Hessian at θ₀; Hessian L-Lipschitz, L ≥ 0; ‖θ₁ − θ₀‖ ≤ D (e.g. from T2.4) | second-order Taylor remainder; a concrete L for `obj` is not derived (stated as a hypothesis) |
| greedy_order | A3, constant gains g > 0, esc 0 = 0, j < k | uses `fresh` and `none_early` at saddle j |
| entered_of_accGain | A3 | contrapositive of `none_early`: the reversal criterion used by H9 |
| T5.1 unique_key_self_influence(_linear) | d nonempty; d's examples identical: feature b·e_pk (b ≠ 0) and one-hot target y; key coordinate zero outside d; masked deletion; λ > 0; linear form also needs m/n ≤ λ/(2b²) | disentangled key makes the problem decouple; b ≠ 0 so the competitor column exists; masked weights match trainer E3 |
| T5.2 memorised_probability, zipf_memorisation_curve | as T5.1 (W only); Zipf: K ≥ 1, λ > 0, A, s, r > 0, r ≤ r′ | the bound is monotone in m/n, and m/n = A r^{−s} decreases in rank |
| T5.3 feldman_corollary | as T5.1 | score = q_y(W) − 1/K ≥ selfInfl/K via e^x ≥ 1 + x |
| T6.1 ndl_attention_limit/rate | at least one position with prev = s; β ≥ 0 for the rate | otherwise ĥ(s, ·) is 0/0 |
| T8 sgd_synchronous_contraction, sgd_coupled_mean_sq | μ > 0, μ ≤ L, 0 < η ≤ 2/(μ+L), co-coercivity of each gradient map (Nesterov Thm 2.1.12) | the co-coercivity inequality is assumed as a hypothesis; it holds for ∇ of μ-strongly-convex L-smooth functions but is not in Mathlib |

T4.2 (stretch) is not stated: BLOCKED(spec). The runbook specifies only "a simplified two-feature ODE".
