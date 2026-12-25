# B1 review, round 3: your round-3 amendments applied

27 statements in `lean/Challenge.lean`, all proved. Comparator accepts them with both kernels (Lean, nanoda). Tamper test: an extra
hypothesis in Solution is rejected (exit 1). Only propext, Quot.sound and Classical.choice are used. **No freeze, no tags.**

## What changed since round 2
| Your item | Lean | Agent readings to check |
|---|---|---|
| A3 accumulated-gain law | `A3AccumulatedGain` and `accGain` (Defs.lean): Γ_k(f) = Σ_{j<k} gainAt j f · (esc(j+1) − esc j); `enters`: \|Γ_{k+1}(next k) − log(θ/σ₀)\| ≤ C; `none_early`: every f with next j ≠ f for all j ≤ k has Γ_{k+1}(f) ≤ log(θ/σ₀) + C | Kept `fresh` (entering features are new). Dropped `gain_pos` and the argmax field. |
| H5–H9 ratios | **T3.5 `accumulated_gain_ratios`**: runs obeying A3 with constant gains g, f₁ then f₂, esc 0 = 0 ⇒ t₂/t₁ → g₁/g₂ and (t₂ − t₁)/t₁ → g₁/g₂ − 1 as σ₀ → 0 | g₁ > g₂ is not needed for the limits; only g₁, g₂ > 0. Helper: `a3_constant_gain` (with constant gains, saddle k is reached at log(θ/σ₀)/g(next k) ± C/g). |
| Sharp discrete T3.3 | **`discrete_escape_sharp`**: \|n − log(θ/σ)/log(1+ηg)\| ≤ (εθ/(g−εθ) + log(1+η(g+εθ)))/log(1+ηg) | Hypotheses η > 0, 0 ≤ ε, σ ≤ θ; "first n" written as ∀ k < n, x_k < θ, and θ ≤ x_n. The per-step log errors sum to ≤ εθ/(g−εθ) (geometric series). The old geometric T3.3 is kept. |
| T1.5b | **`representable_exact`** (λ = 0), **`representable_rate`**: \|q − t\| ≤ ‖W₀‖√(2λ/w_i) for every λ ≥ 0 minimiser, **`representable_limit`** (λ → 0⁺) | Proved through the Hellinger bound (√t − √q)² ≤ excess cross-entropy. The rate is stronger than you asked for. |
| A4 → `A4EscapeShift` | renamed; docstring says the readout part of deletion is tested empirically (H4) | – |
| T4.1, T6.2 as lemmas | headers say "(lemma)"; the paper will label them so | – |
| T4.1b (your item 5) | **`icl_mem_threshold`**: with F_mem(M) = H + λ/2 Σ_{m<M} u_m, F_icl = H + Δ + λc/2, u_m ≥ κ₀ > 0 ⇒ threshold M* exists, M* ≤ (2Δ/λ + c)/κ₀ | Closed forms of H, Δ, κ̄, c in **docs/T41B.md** (digamma/trigamma/Beta-binomial, Monte Carlo test). They are first order in λ (plug-in upper bound); caveats listed there. **Please review.** |
| T6.2 counter-models | rebuilt for the accumulated-gain A3 (feature k grows only during plateau k) | – |

## Unchanged
T1.1, T1.2, T1.5, T2.1–T2.4, T2.6, T3.1, T3.2 (sharp), T3.4 (restart form, still true), T4.1, T7.1, `a2_of_certificate`.

To sign: reply "B1 signed", with any edits.
