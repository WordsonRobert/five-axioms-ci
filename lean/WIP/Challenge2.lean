import FiveAxioms

/-! # Round-4 statements (author round 4: "new statements go into lean/Challenge2.lean")

Kept under `WIP/` because the frozen forbidden-token gate allows `sorry` only in `WIP/` and `Challenge.lean`.
Each statement is proved in `FiveAxioms/Round4.lean` (namespace `Proved2`). `FiveAxioms/Round4Check.lean` is generated
from this file by `tools/check_challenge2.py`: every statement is copied verbatim with its proof replaced by the `Proved2`
term, so the Lean kernel checks that the proof proves exactly this text. Hypotheses: state/STATEMENTS.md. -/

open FiveAxioms Real Finset Filter Topology
open scoped RealInnerProductSpace

namespace Frozen2

/-- L11: the Hessian of log-sum-exp, `diag s - s sᵀ`, is 6-Lipschitz from `ℓ^∞` to entrywise `ℓ¹`. -/
theorem lse_hessian_lipschitz {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {z z' : κ → ℝ} {c : ℝ}
    (h : ∀ i, |z i - z' i| ≤ c) :
    ∑ i, ∑ j, |((if i = j then softmax z i else 0) - softmax z i * softmax z j) -
      ((if i = j then softmax z' i else 0) - softmax z' i * softmax z' j)| ≤ 6 * c :=
  by sorry

/-- T1.2b: at λ = 0, under feature non-degeneracy, the gauge-fixed minimiser is unique. -/
theorem gauge_fixed_unique {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ)
    (hnd : ∀ u : EuclideanSpace ℝ ρ, (∀ i, w i ≠ 0 → ⟪u, (ex i).φ⟫ = 0) → u = 0)
    {W₁ W₂ : Params κ ρ} (hg₁ : ∀ p, ∑ k, W₁ (k, p) = 0) (hg₂ : ∀ p, ∑ k, W₂ (k, p) = 0)
    (h₁ : IsMinOn (obj w ex 0) Set.univ W₁) (h₂ : IsMinOn (obj w ex 0) Set.univ W₂) : W₁ = W₂ :=
  by sorry

/-- T1.3: the ridge minimisers converge to the gauge-fixed λ = 0 minimiser as λ → 0⁺. -/
theorem lambda_to_zero {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) (h1 : ∀ i, ∑ k, (ex i).target k = 1)
    (hnd : ∀ u : EuclideanSpace ℝ ρ, (∀ i, w i ≠ 0 → ⟪u, (ex i).φ⟫ = 0) → u = 0)
    {W₀ : Params κ ρ} (hg₀ : ∀ p, ∑ k, W₀ (k, p) = 0) (h₀ : IsMinOn (obj w ex 0) Set.univ W₀)
    {Wl : ℝ → Params κ ρ} (hWl : ∀ lam, 0 < lam → IsMinOn (obj w ex lam) Set.univ (Wl lam)) :
    Tendsto Wl (𝓝[>] 0) (𝓝 W₀) :=
  by sorry

/-- T1.4: any readout of an N-bounded dictionary is underconfident at large N: on a context whose Bayes
prediction for token `j` is `(N + αQ)/(N + α)`, its weight `w(N) = (q - Q)/(1 - Q)` is below `N/(N + α)`
for every `N > N₀ = α(q̄ - Q)/(1 - q̄)`, `q̄ = 1/(1 + (K-1)e^{-2‖W‖B})`. -/
theorem bounded_dictionary_underconfident {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (hK : 2 ≤ Fintype.card κ) (W : Params κ ρ) (φ : ℕ → EuclideanSpace ℝ ρ) {B : ℝ}
    (hB : ∀ N, ‖φ N‖ ≤ B) (j : κ) {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (hQ1 : Q < 1) (N : ℕ)
    (hN : α * (1 / (1 + (Fintype.card κ - 1) * exp (-2 * ‖W‖ * B)) - Q) /
      (1 - 1 / (1 + (Fintype.card κ - 1) * exp (-2 * ‖W‖ * B))) < N) :
    (softmax (logits W (φ N)) j - Q) / (1 - Q) < N / (N + α) :=
  by sorry

/-- T2.5: second-order two-sided interval for the logit change, `R₂ = ‖φ‖ L D² / (2μ)`. -/
theorem two_sided_removal_interval {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    {F g : Params κ ρ → Params κ ρ} {H : Params κ ρ → Params κ ρ →L[ℝ] Params κ ρ} {L μ D : ℝ}
    (hμ : 0 < μ) (hL0 : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    {θ₀ θ₁ u : Params κ ρ} (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H θ₀ v, v⟫) (h₀ : F θ₀ = 0) (h₁ : F θ₁ = g θ₁)
    (hu : H θ₀ u = g θ₁) (hD : ‖θ₁ - θ₀‖ ≤ D) (φ : EuclideanSpace ℝ ρ) (k : κ) :
    logits u φ k - ‖φ‖ * (L / (2 * μ) * D ^ 2) ≤ logits θ₁ φ k - logits θ₀ φ k ∧
      logits θ₁ φ k - logits θ₀ φ k ≤ logits u φ k + ‖φ‖ * (L / (2 * μ) * D ^ 2) :=
  by sorry

/-- A3 consequence (H5–H8): with constant positive gains, entry order is greedy up to the factor
`(L + C)/(L - C)`, `L = log(θ/σ₀)`. -/
theorem greedy_order {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    {R : Run κ ρ ι Ctx Doc Feat} {θ σ₀ C : ℝ} (hA3 : A3AccumulatedGain R θ σ₀ C) {g : Feat → ℝ}
    (hg : ∀ j f, R.gainAt j f = g f) (hpos : ∀ f, 0 < g f) (h0 : R.esc 0 = 0) {j k : ℕ} (hjk : j < k) :
    g (R.next k) * (Real.log (θ / σ₀) - C) ≤ g (R.next j) * (Real.log (θ / σ₀) + C) :=
  by sorry

/-- A3 consequence (H9, stage reversals): a feature whose accumulated gain before saddle `k + 1` exceeds
`log(θ/σ₀) + C` has entered by saddle `k`. -/
theorem entered_of_accGain {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    {R : Run κ ρ ι Ctx Doc Feat} {θ σ₀ C : ℝ} (hA3 : A3AccumulatedGain R θ σ₀ C) {k : ℕ} {f : Feat}
    (h : Real.log (θ / σ₀) + C < accGain R (k + 1) f) : ∃ j ≤ k, R.next j = f :=
  by sorry

/-- T5.1: a document whose key feature occurs in nothing else (m identical examples, masked deletion) has
mean self-influence at least `(1 - 1/K) x b² / (4 x b² + 2λ)`, `x = m/n`. -/
theorem unique_key_self_influence {κ ρ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι) (hm : d.Nonempty)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') :
    (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam) ≤
      1 / (d.card : ℝ) * ∑ i ∈ d, (ce W' (ex i) - ce W (ex i)) :=
  by sorry

/-- T5.1 (linear form): `selfInfl ≥ κ m/n` with `κ = b²(1 - 1/K)/(4λ)` whenever `m/n ≤ λ/(2b²)`. -/
theorem unique_key_self_influence_linear {κ ρ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ]
    [DecidableEq ρ] [Fintype ι] [DecidableEq ι] [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (hm : d.Nonempty) (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W')
    (hsmall : (d.card : ℝ) / Fintype.card ι ≤ lam / (2 * b ^ 2)) :
    b ^ 2 * (1 - 1 / (Fintype.card κ : ℝ)) / (4 * lam) * ((d.card : ℝ) / Fintype.card ι) ≤
      1 / (d.card : ℝ) * ∑ i ∈ d, (ce W' (ex i) - ce W (ex i)) :=
  by sorry

/-- T5.2: memorised probability of a unique-key example is at least `(1/K) exp(B(m/n))`, `B` the T5.1 bound. -/
theorem memorised_probability {κ ρ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W) {i : ι} (hi : i ∈ d) :
    1 / (Fintype.card κ : ℝ) * exp ((1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)) ≤ softmax (logits W (ex i).φ) y :=
  by sorry

/-- T5.2 (Zipf curve): with key frequency `m/n = A r^{-s}`, the bound is antitone in the rank `r`. -/
theorem zipf_memorisation_curve {K b lam A s r r' : ℝ} (hK : 1 ≤ K) (hl : 0 < lam) (hA : 0 < A)
    (hs : 0 < s) (hr : 0 < r) (hrr : r ≤ r') :
    1 / K * exp ((1 - 1 / K) * (A * r' ^ (-s)) * b ^ 2 / (4 * (A * r' ^ (-s)) * b ^ 2 + 2 * lam)) ≤
      1 / K * exp ((1 - 1 / K) * (A * r ^ (-s)) * b ^ 2 / (4 * (A * r ^ (-s)) * b ^ 2 + 2 * lam)) :=
  by sorry

/-- T5.3 (Feldman corollary): the memorisation score `q_y(with d) - q_y(without d)` of a unique-key example
is at least `(1/K)` times the T5.1 bound. -/
theorem feldman_corollary {κ ρ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] [Nonempty κ] (ex : ι → Example κ ρ) (d : Finset ι)
    (pk : ρ) {b : ℝ} (hb : b ≠ 0) (y : κ)
    (hd : ∀ i ∈ d, (ex i).φ = EuclideanSpace.single pk b ∧ (ex i).target = fun k => if k = y then 1 else 0)
    (hoff : ∀ i ∉ d, (ex i).φ pk = 0) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') {i : ι} (hi : i ∈ d) :
    (1 - 1 / (Fintype.card κ : ℝ)) * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 /
        ((Fintype.card κ : ℝ) * (4 * ((d.card : ℝ) / Fintype.card ι) * b ^ 2 + 2 * lam)) ≤
      softmax (logits W (ex i).φ) y - softmax (logits W' (ex i).φ) y :=
  by sorry

/-- T6.1 (simplified NDL model): with the first layer copying the previous token (`prev t`) and the second
attending with score `β · 1[prev t = s]`, the attention output converges to the empirical transition
frequency `ĥ(s, k)` as `β → ∞`. -/
theorem ndl_attention_limit {n : ℕ} {κ : Type*} [DecidableEq κ] (prev x : Fin n → κ) (s k : κ)
    (hs : ∃ t, prev t = s) :
    Tendsto (fun β : ℝ => ∑ t, softmax (fun t' => β * (if prev t' = s then 1 else 0)) t *
        (if x t = k then 1 else 0)) atTop
      (𝓝 (((univ.filter fun t => prev t = s ∧ x t = k).card : ℝ) / (univ.filter fun t => prev t = s).card)) :=
  by sorry

/-- T6.1 (rate): the attention output is within `n e^{-β}/N_s` of `ĥ(s, k)` for `β ≥ 0`, so A1 holds with
`δ = ‖W‖ · √K · n e^{-β} / N_s` for any readout `W`. -/
theorem ndl_attention_rate {n : ℕ} {κ : Type*} [DecidableEq κ] (prev x : Fin n → κ) (s k : κ)
    (hs : ∃ t, prev t = s) {β : ℝ} (hβ : 0 ≤ β) :
    |∑ t, softmax (fun t' => β * (if prev t' = s then 1 else 0)) t * (if x t = k then 1 else 0) -
        ((univ.filter fun t => prev t = s ∧ x t = k).card : ℝ) / (univ.filter fun t => prev t = s).card| ≤
      n * exp (-β) / (univ.filter fun t => prev t = s).card :=
  by sorry

/-- T8: synchronously coupled (S)GD contracts at rate `1 - ημ` for gradient maps with the strongly-convex,
`L`-smooth co-coercivity inequality (Nesterov 2004, Thm 2.1.12), `η ≤ 2/(μ + L)`. -/
theorem sgd_synchronous_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℕ → E → E} {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hη2 : η ≤ 2 / (μ + L))
    (hcoc : ∀ t x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖F t x - F t y‖ ^ 2 ≤ ⟪F t x - F t y, x - y⟫)
    (x y : ℕ → E) (hx : ∀ t, x (t + 1) = x t - η • F t (x t)) (hy : ∀ t, y (t + 1) = y t - η • F t (y t))
    (t : ℕ) : ‖x t - y t‖ ≤ (1 - η * μ) ^ t * ‖x 0 - y 0‖ :=
  by sorry

/-- T8 (W₂ upper bound): the mean squared distance of synchronously coupled pairs contracts by `(1 - ημ)²` per step. -/
theorem sgd_coupled_mean_sq {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype P]
    {F : P → ℕ → E → E} {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hη2 : η ≤ 2 / (μ + L))
    (hcoc : ∀ p t x y, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖F p t x - F p t y‖ ^ 2 ≤
      ⟪F p t x - F p t y, x - y⟫)
    (x y : P → ℕ → E) (hx : ∀ p t, x p (t + 1) = x p t - η • F p t (x p t))
    (hy : ∀ p t, y p (t + 1) = y p t - η • F p t (y p t)) (t : ℕ) :
    ∑ p, ‖x p t - y p t‖ ^ 2 ≤ (1 - η * μ) ^ (2 * t) * ∑ p, ‖x p 0 - y p 0‖ ^ 2 :=
  by sorry

end Frozen2
