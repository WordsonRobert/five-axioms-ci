import FiveAxioms

/-! # Proofs of the statements in `Challenge.lean` -/

open FiveAxioms
open scoped Matrix

namespace Frozen

/-- T1.1 -/
theorem plateau_unique {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) (h0 : ∀ i k, 0 ≤ (ex i).target k)
    (h1 : ∀ i, ∑ k, (ex i).target k = 1) {lam : ℝ} (hl : 0 < lam) :
    ∃! W : Params κ ρ, IsMinOn (obj w ex lam) Set.univ W :=
  existsUnique_isMinOn_obj hw ex h0 h1 hl

/-- T1.2 -/
theorem moment_projection {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {lam : ℝ} (hl : 0 ≤ lam) (W : Params κ ρ) :
    IsMinOn (obj w ex lam) Set.univ W ↔ ∑ i, w i • ceGrad W (ex i) = -(lam • W) :=
  (isMinOn_obj_iff hw ex hl W).trans add_eq_zero_iff_eq_neg

/-- T1.5 -/
theorem mlp_log_feature {κ : Type*} [Fintype κ] [Nonempty κ] :
    ∃ W : Params κ κ, ∀ p : κ → ℝ, (∀ k, 0 < p k) → ∑ k, p k = 1 →
      ∀ k, softmax (logits W (WithLp.toLp 2 fun j => Real.log (p j))) k = p k :=
  by classical exact log_feature_representable

/-- T1.5 -/
theorem mlp_prob_feature_fails :
    ¬ ∃ W : Params (Fin 2) (Fin 3), ∀ p ∈ ({1/10, 1/4, 1/2} : Set ℝ),
      softmax (logits W (WithLp.toLp 2 ![1, p, 1 - p])) 0 = p :=
  prob_feature_not_representable

/-- T2.1 -/
theorem representer_any_iterate {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] (w : ι → ℝ)
    (ex : ι → Example κ ρ) {lam : ℝ} (hl : lam ≠ 0) (W : Params κ ρ) :
    W = (1 / lam) • ∑ i, w i •
        outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ
      + (1 / lam) • gradObj w ex lam W :=
  FiveAxioms.representer_any_iterate w ex hl W

/-- T2.2 -/
theorem logit_decomposition {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] (w : ι → ℝ)
    (ex : ι → Example κ ρ) {lam : ℝ} (hl : 0 < lam) (W : Params κ ρ)
    (φ : EuclideanSpace ℝ ρ) (k : κ) :
    |logits W φ k - ∑ i, w i / lam *
      logits (outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ) φ k|
      ≤ ‖gradObj w ex lam W‖ * ‖φ‖ / lam :=
  FiveAxioms.logit_decomposition w ex hl W φ k

/-- T2.3 -/
theorem iterate_certificate {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {lam : ℝ} (hl : 0 < lam) {Wopt : Params κ ρ}
    (hopt : IsMinOn (obj w ex lam) Set.univ Wopt) (W : Params κ ρ) :
    ‖W - Wopt‖ ≤ ‖gradObj w ex lam W‖ / lam :=
  FiveAxioms.iterate_certificate hw ex hl hopt W

/-- T2.4 -/
theorem certified_removal_mean {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] [DecidableEq ι]
    (ex : ι → Example κ ρ) (d : Finset ι) (hd : d.card < Fintype.card ι) {lam : ℝ} (hl : 0 < lam)
    {W W' : Params κ ρ} (h : IsMinOn (obj (meanWeights Finset.univ) ex lam) Set.univ W)
    (h' : IsMinOn (obj (meanWeights dᶜ) ex lam) Set.univ W') :
    ‖W - W'‖ ≤ ‖∑ i ∈ d, (ceGrad W (ex i) + lam • W)‖ /
      (lam * (Fintype.card ι - d.card)) :=
  FiveAxioms.certified_removal_mean ex d hd hl h h'

/-- T2.4 -/
theorem certified_removal_masked {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] [DecidableEq ι]
    (ex : ι → Example κ ρ) (d : Finset ι) {lam : ℝ} (hl : 0 < lam) {W W' : Params κ ρ}
    (h : IsMinOn (obj (maskedWeights ∅) ex lam) Set.univ W)
    (h' : IsMinOn (obj (maskedWeights d) ex lam) Set.univ W') :
    ‖W - W'‖ ≤ ‖∑ i ∈ d, ceGrad W (ex i)‖ / (lam * Fintype.card ι) :=
  FiveAxioms.certified_removal_masked ex d hl h h'

/-- T2.6 -/
theorem exact_loo_ridge {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) (D : Matrix m n ℝ) (hB : IsUnit (A - Dᵀ * D).det)
    {b w w' : n → ℝ} {y u : m → ℝ} (hw : A *ᵥ w = b) (hw' : (A - Dᵀ * D) *ᵥ w' = b - Dᵀ *ᵥ y)
    (hu : u - (D * A⁻¹ * Dᵀ) *ᵥ u = D *ᵥ w - y) :
    w' = w + A⁻¹ *ᵥ (Dᵀ *ᵥ u) :=
  FiveAxioms.exact_loo_ridge hA D hB hw hw' hu

/-- T3.1 -/
theorem linear_escape_time {x : ℝ → ℝ} {g θ σ τ : ℝ} (hτ : 0 < τ) (hg : 0 < g)
    (hd : ∀ t ∈ Set.Icc 0 τ, HasDerivAt x (g * x t) t)
    (hx : ∀ t ∈ Set.Icc 0 τ, 0 < x t ∧ x t ≤ θ) (h0 : x 0 = σ) (h1 : x τ = θ) :
    τ = Real.log (θ / σ) / g :=
  FiveAxioms.linear_escape_time hτ hg hd hx h0 h1

/-- T3.2 -/
theorem perturbed_escape_bounds {x x' : ℝ → ℝ} {g ε θ σ τ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hgap : ε * θ < g) (hd : ∀ t ∈ Set.Icc 0 τ, HasDerivAt x (x' t) t)
    (hx : ∀ t ∈ Set.Icc 0 τ, 0 < x t ∧ x t ≤ θ) (h0 : x 0 = σ) (h1 : x τ = θ)
    (hlo : ∀ t ∈ Set.Icc 0 τ, x t * (g - ε * x t) ≤ x' t)
    (hhi : ∀ t ∈ Set.Icc 0 τ, x' t ≤ x t * (g + ε * x t)) :
    Real.log (θ / σ) / g - Real.log (1 + ε * θ / g) / g ≤ τ ∧
      τ ≤ Real.log (θ / σ) / g - Real.log (1 - ε * θ / g) / g :=
  FiveAxioms.sharp_escape_bounds hτ hε hgap hd hx h0 h1 hlo hhi

/-- T3.3 -/
theorem discrete_escape {x e : ℕ → ℝ} {η g ε θ : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hgap : ε * θ ≤ g) (h0 : 0 < x 0) (hstep : ∀ k, x (k + 1) = (1 + η * g) * x k + e k)
    (he : ∀ k, |e k| ≤ η * ε * x k ^ 2) (n : ℕ) (hle : ∀ k < n, x k ≤ θ) :
    x 0 * (1 + η * (g - ε * θ)) ^ n ≤ x n ∧ x n ≤ x 0 * (1 + η * (g + ε * θ)) ^ n :=
  FiveAxioms.discrete_escape hη hε hgap h0 hstep he n hle

/-- T3.4 -/
theorem timing_ratio_limit {a b : ℝ → ℝ} {θ g₁ g₂ ε₁ ε₂ : ℝ} (hθ : 0 < θ) (hε₁ : 0 ≤ ε₁)
    (hε₂ : 0 ≤ ε₂) (h₁ : ε₁ * θ < g₁) (h₂ : ε₂ * θ < g₂)
    (ha : ∀ σ ∈ Set.Ioo 0 θ, Escape g₁ ε₁ θ σ (a σ)) (hb : ∀ σ ∈ Set.Ioo 0 θ, Escape g₂ ε₂ θ σ (b σ)) :
    Filter.Tendsto (fun σ => b σ / a σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g₁ / g₂)) :=
  FiveAxioms.timing_ratio_limit hθ hε₁ hε₂ h₁ h₂ ha hb

/-- T4.1 (lemma) -/
theorem icl_vs_memo_boundary {Ficl Fmem : ℕ → ℝ} (h : StrictMono fun M => Fmem M - Ficl M)
    (h0 : Fmem 0 ≤ Ficl 0) (h1 : ∃ M, Ficl M < Fmem M) :
    ∃ Mstar, ∀ M, Mstar < M ↔ Ficl M < Fmem M :=
  FiveAxioms.icl_vs_memo_boundary h h0 h1

/-- T6.2 (lemma) -/
theorem independence_A1 :
    ∃ R : Run (Fin 2) Unit Unit Unit Unit ℕ,
      ¬ A1FiniteDictionary R 0 ∧
      A2PlateauOptimality R (fun _ => 1) id (fun _ _ => 1 / 2) 1 0 ∧
      A3AccumulatedGain R (Real.exp 1) 1 0 ∧
      A4EscapeShift R 0 :=
  CounterModel.not_a1

/-- T6.2 (lemma) -/
theorem independence_A2 :
    ∃ R : Run (Fin 2) Unit Unit Unit Unit ℕ,
      A1FiniteDictionary R 0 ∧
      ¬ A2PlateauOptimality R (fun _ => 1) id (fun _ _ => 1 / 2) 1 0 ∧
      A3AccumulatedGain R (Real.exp 1) 1 0 ∧
      A4EscapeShift R 0 :=
  CounterModel.not_a2

/-- T6.2 (lemma) -/
theorem independence_A3 :
    ∃ R : Run (Fin 2) Unit Unit Unit Unit ℕ,
      A1FiniteDictionary R 0 ∧
      A2PlateauOptimality R (fun _ => 1) id (fun _ _ => 1 / 2) 1 0 ∧
      ¬ A3AccumulatedGain R (Real.exp 1) 1 0 ∧
      A4EscapeShift R 0 :=
  CounterModel.not_a3

/-- T6.2 (lemma) -/
theorem independence_A4 :
    ∃ R : Run (Fin 2) Unit Unit Unit Unit ℕ,
      A1FiniteDictionary R 0 ∧
      A2PlateauOptimality R (fun _ => 1) id (fun _ _ => 1 / 2) 1 0 ∧
      A3AccumulatedGain R (Real.exp 1) 1 0 ∧
      ¬ A4EscapeShift R 0 :=
  CounterModel.not_a4

/-- A2 certificate (author decision Q6) -/
theorem a2_of_certificate {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    [Nonempty κ] {R : Run κ ρ ι Ctx Doc Feat} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {ctx : ι → Ctx}
    {target : ι → κ → ℝ} (h0 : ∀ i k, 0 ≤ target i k) (h1 : ∀ i, ∑ k, target i k = 1)
    {lam δ₂ : ℝ} (hl : 0 < lam)
    (hcert : ∀ t, R.onPlateau t →
      ‖gradObj w (fun i => ⟨R.Φ (R.stage t) (ctx i), target i⟩) lam (R.W t)‖ ≤ lam * δ₂) :
    A2PlateauOptimality R w ctx target lam δ₂ :=
  FiveAxioms.a2_of_certificate hw h0 h1 hl hcert

/-- T7.1 -/
theorem breakdown_bound {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ] (w : ι → ℝ)
    (ex : ι → Example κ ρ) {lam δ : ℝ} (hl : 0 < lam) (W : Params κ ρ)
    (φtrue φ : EuclideanSpace ℝ ρ) {net : κ → ℝ} (hnet : ∀ k, |net k - logits W φtrue k| ≤ δ) :
    ∑ k, |softmax net k - softmax (fun k => ∑ i, w i / lam *
      logits (outer (fun k => (ex i).target k - softmax (logits W (ex i).φ) k) (ex i).φ) φ k) k|
      ≤ 2 * (δ + ‖gradObj w ex lam W‖ * ‖φ‖ / lam) + 2 * (‖W‖ * ‖φtrue - φ‖) :=
  FiveAxioms.breakdown_bound w ex hl W φtrue φ hnet

/-- T3.3 sharp -/
theorem discrete_escape_sharp {x e : ℕ → ℝ} {η g ε θ σ : ℝ} {n : ℕ} (hη : 0 < η) (hε : 0 ≤ ε)
    (hgap : ε * θ < g) (hσ : 0 < σ) (hσθ : σ ≤ θ) (h0 : x 0 = σ)
    (hstep : ∀ k, x (k + 1) = (1 + η * g) * x k + e k) (he : ∀ k, |e k| ≤ η * ε * x k ^ 2)
    (hbefore : ∀ k < n, x k < θ) (hn : θ ≤ x n) :
    |(n : ℝ) - Real.log (θ / σ) / Real.log (1 + η * g)| ≤
      (ε * θ / (g - ε * θ) + Real.log (1 + η * (g + ε * θ))) / Real.log (1 + η * g) :=
  FiveAxioms.discrete_escape_sharp hη hε hgap hσ hσθ h0 hstep he hbefore hn

/-- T3.5 accumulated-gain timing (H5-H9) -/
theorem accumulated_gain_ratios {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]
    (R : ℝ → Run κ ρ ι Ctx Doc Feat) {g : Feat → ℝ} {θ C : ℝ} {f₁ f₂ : Feat} (hθ : 0 < θ)
    (h₁ : 0 < g f₁) (h₂ : 0 < g f₂)
    (hA : ∀ σ ∈ Set.Ioo 0 θ, A3AccumulatedGain (R σ) θ σ C) (hg : ∀ σ j f, (R σ).gainAt j f = g f)
    (h0 : ∀ σ, (R σ).esc 0 = 0) (hn0 : ∀ σ, (R σ).next 0 = f₁) (hn1 : ∀ σ, (R σ).next 1 = f₂) :
    Filter.Tendsto (fun σ => (R σ).esc 2 / (R σ).esc 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g f₁ / g f₂)) ∧
      Filter.Tendsto (fun σ => ((R σ).esc 2 - (R σ).esc 1) / (R σ).esc 1) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (g f₁ / g f₂ - 1)) :=
  FiveAxioms.accumulated_gain_ratios R hθ h₁ h₂ hA hg h0 hn0 hn1

/-- T1.5b (exact) -/
theorem representable_exact {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {W₀ : Params κ ρ}
    (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k)
    {W : Params κ ρ} (hW : IsMinOn (obj w ex 0) Set.univ W) (i : ι) (hi : 0 < w i) (k : κ) :
    softmax (logits W (ex i).φ) k = (ex i).target k :=
  FiveAxioms.representable_exact hw ex hW₀ hW i hi k

/-- T1.5b (rate) -/
theorem representable_rate {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {W₀ : Params κ ρ}
    (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k) {lam : ℝ}
    (hl : 0 ≤ lam) {W : Params κ ρ} (hW : IsMinOn (obj w ex lam) Set.univ W) (i : ι) (hi : 0 < w i)
    (k : κ) :
    |softmax (logits W (ex i).φ) k - (ex i).target k| ≤ ‖W₀‖ * Real.sqrt (2 * lam / w i) :=
  FiveAxioms.representable_rate hw ex hW₀ hl hW i hi k

/-- T1.5b (limit) -/
theorem representable_limit {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {W₀ : Params κ ρ}
    (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k)
    (Wf : ℝ → Params κ ρ) (hWf : ∀ lam > 0, IsMinOn (obj w ex lam) Set.univ (Wf lam)) (i : ι)
    (hi : 0 < w i) (k : κ) :
    Filter.Tendsto (fun lam => softmax (logits (Wf lam) (ex i).φ) k) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((ex i).target k)) :=
  FiveAxioms.representable_limit hw ex hW₀ Wf hWf i hi k

/-- T4.1b (lemma) -/
theorem icl_mem_threshold {H Δ lam c κ₀ : ℝ} {u : ℕ → ℝ} (hΔ : 0 ≤ Δ) (hc : 0 ≤ c) (hl : 0 < lam)
    (hκ : 0 < κ₀) (hu : ∀ m, κ₀ ≤ u m) :
    ∃ Mstar : ℕ, (∀ M, Mstar < M ↔ fIcl H Δ lam c M < fMem H lam u M) ∧
      (Mstar : ℝ) ≤ (2 * Δ / lam + c) / κ₀ :=
  FiveAxioms.icl_mem_threshold hΔ hc hl hκ hu

end Frozen
