import FiveAxioms.Objective
import FiveAxioms.Timing

/-! # Author decisions, round 3: accumulated-gain timing, sharp discrete escape, T1.5b, T4.1b -/

open Finset Real Set Filter Topology

namespace FiveAxioms

section AccGain
variable {κ ρ ι Ctx Doc Feat : Type*} [Fintype κ] [Fintype ρ] [Fintype ι]

/-- With constant gains, the accumulated gain telescopes. -/
theorem accGain_const {R : Run κ ρ ι Ctx Doc Feat} {g : Feat → ℝ} (hg : ∀ j f, R.gainAt j f = g f)
    (k : ℕ) (f : Feat) : accGain R k f = g f * (R.esc k - R.esc 0) := by
  simp only [accGain, hg, ← mul_sum, sum_range_sub (fun j => R.esc j)]

/-- A3 with constant gains: saddle `k` is reached at `esc (k+1) ≈ log (θ/σ₀) / g (next k)`. -/
theorem a3_constant_gain {R : Run κ ρ ι Ctx Doc Feat} {θ σ₀ C : ℝ}
    (hA : A3AccumulatedGain R θ σ₀ C) {g : Feat → ℝ} (hg : ∀ j f, R.gainAt j f = g f)
    (h0 : R.esc 0 = 0) (k : ℕ) : |g (R.next k) * R.esc (k + 1) - log (θ / σ₀)| ≤ C := by
  have := hA.enters k
  rwa [accGain_const hg, h0, sub_zero] at this

/-- **H5–H9 timing (author round 3).** Runs obeying A3 with constant gains, features `f₁` then `f₂`
entering at saddles `0` and `1`: as `σ₀ → 0`, `t₂/t₁ → g₁/g₂` and `(t₂ - t₁)/t₁ → g₁/g₂ - 1`. -/
theorem accumulated_gain_ratios (R : ℝ → Run κ ρ ι Ctx Doc Feat) {g : Feat → ℝ} {θ C : ℝ}
    {f₁ f₂ : Feat} (hθ : 0 < θ) (h₁ : 0 < g f₁) (h₂ : 0 < g f₂)
    (hA : ∀ σ ∈ Ioo 0 θ, A3AccumulatedGain (R σ) θ σ C) (hg : ∀ σ j f, (R σ).gainAt j f = g f)
    (h0 : ∀ σ, (R σ).esc 0 = 0) (hn0 : ∀ σ, (R σ).next 0 = f₁) (hn1 : ∀ σ, (R σ).next 1 = f₂) :
    Tendsto (fun σ => (R σ).esc 2 / (R σ).esc 1) (𝓝[>] 0) (𝓝 (g f₁ / g f₂)) ∧
      Tendsto (fun σ => ((R σ).esc 2 - (R σ).esc 1) / (R σ).esc 1) (𝓝[>] 0)
        (𝓝 (g f₁ / g f₂ - 1)) := by
  set C' := max (C / g f₁) (C / g f₂)
  have bnd : ∀ {G : ℝ} (hG : 0 < G) (t L : ℝ), |G * t - L| ≤ C → |t - L / G| ≤ C / G := by
    intro G hG t L h
    have e : t - L / G = (G * t - L) / G := by field_simp
    rw [e, abs_div, abs_of_pos hG]; exact div_le_div_of_nonneg_right h hG.le
  have ha : ∀ σ ∈ Ioo 0 θ, |(R σ).esc 1 - log (θ / σ) / g f₁| ≤ C' := fun σ hσ => by
    have := a3_constant_gain (hA σ hσ) (hg σ) (h0 σ) 0
    rw [hn0] at this
    exact (bnd h₁ _ _ this).trans (le_max_left _ _)
  have hb : ∀ σ ∈ Ioo 0 θ, |(R σ).esc 2 - log (θ / σ) / g f₂| ≤ C' := fun σ hσ => by
    have := a3_constant_gain (hA σ hσ) (hg σ) (h0 σ) 1
    rw [hn1] at this
    exact (bnd h₂ _ _ this).trans (le_max_right _ _)
  have lim := timing_ratio_limit_of_bounded hθ h₁ h₂ ha hb
  refine ⟨lim, (lim.sub_const 1).congr' ?_⟩
  have hL : Tendsto (fun σ : ℝ => log (θ / σ)) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hθ)
  filter_upwards [hL.eventually_gt_atTop (g f₁ * C'), Ioo_mem_nhdsGT hθ] with σ hσ hmem
  have h1 := abs_le.mp (ha σ hmem)
  have : C' < log (θ / σ) / g f₁ := by rw [lt_div_iff₀ h₁, mul_comm]; exact hσ
  have hpos : 0 < (R σ).esc 1 := by linarith [h1.1]
  rw [sub_div, div_self hpos.ne']

end AccGain

/-! ## T3.3, sharp discrete version -/

/-- **T3.3 sharp (author round 3).** If `x_{k+1} = (1+ηg) x_k + e_k` with `|e_k| ≤ η ε x_k²`,
`εθ < g`, and `n` is the first step with `x_n ≥ θ`, then `n` is `log(θ/σ)/log(1+ηg)` up to a
constant that does not depend on `σ`. -/
theorem discrete_escape_sharp {x e : ℕ → ℝ} {η g ε θ σ : ℝ} {n : ℕ} (hη : 0 < η) (hε : 0 ≤ ε)
    (hgap : ε * θ < g) (hσ : 0 < σ) (hσθ : σ ≤ θ) (h0 : x 0 = σ)
    (hstep : ∀ k, x (k + 1) = (1 + η * g) * x k + e k) (he : ∀ k, |e k| ≤ η * ε * x k ^ 2)
    (hbefore : ∀ k < n, x k < θ) (hn : θ ≤ x n) :
    |(n : ℝ) - log (θ / σ) / log (1 + η * g)| ≤
      (ε * θ / (g - ε * θ) + log (1 + η * (g + ε * θ))) / log (1 + η * g) := by
  have hθ : 0 < θ := hσ.trans_le hσθ
  have hεθ : 0 ≤ ε * θ := mul_nonneg hε hθ.le
  have hg : 0 < g := by linarith
  set a := 1 + η * g with ha
  set r := 1 + η * (g - ε * θ) with hr
  set b := 1 + η * (g + ε * θ) with hb
  have hr1 : 1 < r := by have := mul_pos hη (sub_pos.mpr hgap); linarith
  have hra : r ≤ a := by have := mul_nonneg hη.le hεθ; nlinarith
  have hab : a ≤ b := by have := mul_nonneg hη.le hεθ; nlinarith
  have hla : 0 < log a := log_pos (by nlinarith [mul_pos hη hg])
  have hlb : 0 ≤ log b := log_nonneg (by linarith)
  have hD : 0 ≤ ε * θ / (g - ε * θ) := div_nonneg hεθ (by linarith)
  -- one step, while below θ
  have grow : ∀ k < n, 0 < x k → r * x k ≤ x (k + 1) ∧ x (k + 1) ≤ b * x k := by
    intro k hk hx
    have hxθ := hbefore k hk
    have hq : η * ε * x k ^ 2 ≤ η * (ε * θ) * x k := by
      have := mul_le_mul_of_nonneg_left hxθ.le (mul_nonneg (mul_nonneg hη.le hε) hx.le)
      nlinarith
    have := abs_le.mp (he k)
    rw [hstep k]
    constructor <;> nlinarith
  have pos : ∀ k ≤ n, 0 < x k := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact hσ
    | succ k ih =>
      intro hk
      have hx := ih (by omega)
      exact lt_of_lt_of_le (by positivity) (grow k (by omega) hx).1
  -- per-step log error
  have steplog : ∀ k < n, |log (x (k + 1)) - log (x k) - log a| ≤ η * ε * x k / r := by
    intro k hk
    have hx := pos k hk.le
    have hx1 := pos (k + 1) hk
    have hxθ := hbefore k hk
    obtain ⟨g1, -⟩ := grow k hk hx
    have hapos : 0 < a := by linarith
    set y := x (k + 1) / (a * x k) with hy
    have hypos : 0 < y := div_pos hx1 (mul_pos hapos hx)
    have hlog : log (x (k + 1)) - log (x k) - log a = log y := by
      rw [hy, log_div hx1.ne' (mul_pos hapos hx).ne', log_mul hapos.ne' hx.ne']; ring
    have hy1 : |y - 1| ≤ η * ε * x k / a := by
      have e1 : y - 1 = e k / (a * x k) := by
        rw [hy, hstep k]; field_simp; ring
      rw [e1, abs_div, abs_of_pos (mul_pos hapos hx), div_le_div_iff₀ (mul_pos hapos hx) hapos]
      have := he k
      nlinarith
    have hyr : r / a ≤ y := by
      rw [hy, div_le_div_iff₀ hapos (mul_pos hapos hx)]; nlinarith
    have hb1 : η * ε * x k / a ≤ η * ε * x k / r :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hra
    rw [hlog, abs_le]
    constructor
    · have l1 := one_sub_inv_le_log_of_pos hypos
      rcases le_or_gt 1 y with h | h
      · have : 0 ≤ 1 - y⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h
        have : 0 ≤ η * ε * x k / r := by positivity
        linarith
      · -- 1 - 1/y = (y - 1)/y ≥ (y - 1) · a / r
        have hyinv : y⁻¹ ≤ a / r := by
          rw [inv_le_comm₀ hypos (div_pos hapos (by linarith)), inv_div]; exact hyr
        have e2 : 1 - y⁻¹ = (y - 1) * y⁻¹ := by field_simp
        have hneg : y - 1 < 0 := by linarith
        have h3 : (y - 1) * (a / r) ≤ (y - 1) * y⁻¹ := mul_le_mul_of_nonpos_left hyinv hneg.le
        have h4 : -(η * ε * x k / a) ≤ y - 1 := (abs_le.mp hy1).1
        have h5 : -(η * ε * x k / a) * (a / r) = -(η * ε * x k / r) := by
          field_simp
        have h6 : -(η * ε * x k / a) * (a / r) ≤ (y - 1) * (a / r) :=
          mul_le_mul_of_nonneg_right h4 (div_pos hapos (by linarith)).le
        linarith
    · have := log_le_sub_one_of_pos hypos
      linarith [(abs_le.mp hy1).2]
  -- geometric sum
  have gsum : ∀ m < n, ∑ k ∈ range (m + 1), x k ≤ x m * (r / (r - 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hx := pos 0 hm.le
      simp only [zero_add, sum_range_one]
      have : 1 ≤ r / (r - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    | succ m ih =>
      intro hm
      have hxm := pos m (by omega)
      obtain ⟨g1, -⟩ := grow m (by omega) hxm
      rw [sum_range_succ]
      have := ih (by omega)
      have e3 : x m * (r / (r - 1)) ≤ x (m + 1) / (r - 1) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]; linarith
      have e4 : x (m + 1) / (r - 1) + x (m + 1) = x (m + 1) * (r / (r - 1)) := by
        field_simp; ring
      linarith
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have : σ = θ := le_antisymm hσθ (h0 ▸ hn)
    rw [this, div_self hθ.ne', log_one, zero_div, Nat.cast_zero, sub_zero, abs_zero]
    positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hxm := pos m (by omega)
  have hxn := pos (m + 1) le_rfl
  -- telescoping
  have tel : log (x (m + 1)) - log σ - (↑(m + 1) : ℝ) * log a
      = ∑ k ∈ range (m + 1), (log (x (k + 1)) - log (x k) - log a) := by
    rw [sum_sub_distrib, sum_range_sub (fun k => log (x k)), h0, sum_const, card_range,
      nsmul_eq_mul]
  have hsum : |log (x (m + 1)) - log σ - (↑(m + 1) : ℝ) * log a| ≤ ε * θ / (g - ε * θ) := by
    rw [tel]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun k hk => steplog k (mem_range.mp hk)).trans ?_
    rw [← sum_div, ← mul_sum]
    have := gsum m (by omega)
    have hxmθ := hbefore m (by omega)
    have e5 : ε * θ / (g - ε * θ) = η * ε * (θ * (r / (r - 1))) / r := by
      rw [hr]; field_simp; ring
    rw [e5]
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hη.le hε)
    calc ∑ k ∈ range (m + 1), x k ≤ x m * (r / (r - 1)) := this
      _ ≤ θ * (r / (r - 1)) :=
        mul_le_mul_of_nonneg_right hxmθ.le (div_pos (by linarith) (by linarith)).le
  have hup : log (x (m + 1)) ≤ log θ + log b := by
    rw [← log_mul hθ.ne' (by linarith)]
    apply log_le_log hxn
    obtain ⟨-, g2⟩ := grow m (by omega) hxm
    have := hbefore m (by omega)
    nlinarith
  have hlo : log θ ≤ log (x (m + 1)) := log_le_log hθ hn
  have hL : log (θ / σ) = log θ - log σ := log_div hθ.ne' hσ.ne'
  have key : |(↑(m + 1) : ℝ) * log a - log (θ / σ)| ≤ ε * θ / (g - ε * θ) + log b := by
    rw [abs_le] at hsum ⊢; rw [hL]; constructor <;> linarith
  have e6 : (↑(m + 1) : ℝ) - log (θ / σ) / log a = ((↑(m + 1) : ℝ) * log a - log (θ / σ)) / log a := by
    field_simp
  rw [e6, abs_div, abs_of_pos hla]
  exact div_le_div_of_nonneg_right key hla.le

/-! ## T1.5b: representable targets -/

section Representable
variable {κ ρ ι : Type*} [Fintype κ] [Fintype ρ] [Fintype ι] [Nonempty κ]

/-- `(√t - √q)² ≤ t (log t - log q) + q - t` for `t, q > 0`. -/
theorem hellinger_term_le {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    (√t - √q) ^ 2 ≤ t * (log t - log q) + (q - t) := by
  have hst := sqrt_pos.mpr ht
  have hsq := sqrt_pos.mpr hq
  have hl : log q - log t = 2 * log (√q / √t) := by
    rw [log_div hsq.ne' hst.ne', log_sqrt ht.le, log_sqrt hq.le]; ring
  have h1 := log_le_sub_one_of_pos (div_pos hsq hst)
  have ht2 : √t ^ 2 = t := sq_sqrt ht.le
  have hq2 : √q ^ 2 = q := sq_sqrt hq.le
  have h2 : t * (√q / √t) = √t * √q := by
    field_simp; nlinarith [ht2]
  have : t * (log q - log t) ≤ 2 * (√t * √q) - 2 * t := by
    rw [hl]
    have := mul_le_mul_of_nonneg_left h1 ht.le
    nlinarith
  nlinarith

/-- Gibbs/Hellinger: if the target is the softmax of `z₀`, the excess cross-entropy of `z` bounds
the squared error of every coordinate, `(t_k - q_k)² ≤ 4 (ce z - ce z₀)`. -/
theorem sq_err_le_excess_ce {W W₀ : Params κ ρ} {e : Example κ ρ}
    (h : ∀ k, softmax (logits W₀ e.φ) k = e.target k) (k : κ) :
    (e.target k - softmax (logits W e.φ) k) ^ 2 ≤ 4 * (ce W e - ce W₀ e) := by
  set t := e.target
  set q := softmax (logits W e.φ)
  have ht : ∀ j, 0 < t j := fun j => h j ▸ softmax_pos _ j
  have hq : ∀ j, 0 < q j := fun j => softmax_pos _ j
  have hts : ∑ j, t j = 1 := by
    rw [← sum_softmax (logits W₀ e.φ)]; exact sum_congr rfl fun j _ => (h j).symm
  have hqs : ∑ j, q j = 1 := sum_softmax _
  -- cross entropies as -∑ t log
  have ceq : ∀ V : Params κ ρ, ce V e = -∑ j, t j * log (softmax (logits V e.φ) j) := by
    intro V
    simp only [ce, log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, hts, one_mul]
    ring
  have hD : ce W e - ce W₀ e = ∑ j, t j * (log (t j) - log (q j)) := by
    rw [ceq W, ceq W₀]
    have : ∀ j, softmax (logits W₀ e.φ) j = t j := h
    simp only [this, mul_sub, sum_sub_distrib]; ring
  have hsum : ∑ j, (√(t j) - √(q j)) ^ 2 ≤ ce W e - ce W₀ e := by
    rw [hD]
    calc ∑ j, (√(t j) - √(q j)) ^ 2 ≤ ∑ j, (t j * (log (t j) - log (q j)) + (q j - t j)) :=
          sum_le_sum fun j _ => hellinger_term_le (ht j) (hq j)
      _ = ∑ j, t j * (log (t j) - log (q j)) := by
          rw [sum_add_distrib, sum_sub_distrib, hqs, hts, sub_self, add_zero]
  have hk : (√(t k) - √(q k)) ^ 2 ≤ ce W e - ce W₀ e :=
    (single_le_sum (f := fun j => (√(t j) - √(q j)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans hsum
  have htk1 : t k ≤ 1 := hts ▸ single_le_sum (fun j _ => (ht j).le) (mem_univ k)
  have hqk1 : q k ≤ 1 := hqs ▸ single_le_sum (fun j _ => (hq j).le) (mem_univ k)
  have s1 : √(t k) ≤ 1 := sqrt_le_one.mpr htk1
  have s2 : √(q k) ≤ 1 := sqrt_le_one.mpr hqk1
  have e1 : t k - q k = (√(t k) - √(q k)) * (√(t k) + √(q k)) := by
    linear_combination -(sq_sqrt (ht k).le) + sq_sqrt (hq k).le
  have e2 : (√(t k) + √(q k)) ^ 2 ≤ 4 := by
    have := sqrt_nonneg (t k); have := sqrt_nonneg (q k); nlinarith
  rw [e1, mul_pow]
  nlinarith [sq_nonneg (√(t k) - √(q k))]

/-- **T1.5b (rate).** If some readout `W₀` reproduces the target of every example with positive
weight, every minimiser of the `λ`-regularised objective (`λ ≥ 0`) predicts those targets up to
`‖W₀‖ √(2λ / w_i)`. -/
theorem representable_rate {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ) {W₀ : Params κ ρ}
    (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k) {lam : ℝ}
    (hl : 0 ≤ lam) {W : Params κ ρ} (hW : IsMinOn (obj w ex lam) univ W) (i : ι) (hi : 0 < w i)
    (k : κ) :
    |softmax (logits W (ex i).φ) k - (ex i).target k| ≤ ‖W₀‖ * √(2 * lam / w i) := by
  set d := fun j => ce W (ex j) - ce W₀ (ex j)
  have hd : ∀ j, 0 < w j → 0 ≤ d j := fun j hj => by
    have := sq_err_le_excess_ce (W := W) (hW₀ j hj) k
    have := sq_nonneg ((ex j).target k - softmax (logits W (ex j).φ) k)
    simp only [d]; linarith
  have hterm : ∀ j, 0 ≤ w j * d j := fun j => by
    rcases (hw j).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le (hd j h)
  have hmin : obj w ex lam W ≤ obj w ex lam W₀ := hW (mem_univ W₀)
  have htot : ∑ j, w j * d j ≤ lam / 2 * ‖W₀‖ ^ 2 := by
    simp only [obj] at hmin
    have : 0 ≤ lam / 2 * ‖W‖ ^ 2 := by positivity
    simp only [d, mul_sub, sum_sub_distrib]
    linarith
  have hi' : w i * d i ≤ lam / 2 * ‖W₀‖ ^ 2 :=
    (single_le_sum (f := fun j => w j * d j) (fun j _ => hterm j) (mem_univ i)).trans htot
  have hdi : d i ≤ lam * ‖W₀‖ ^ 2 / (2 * w i) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsq := sq_err_le_excess_ce (W := W) (hW₀ i hi) k
  have hR : (‖W₀‖ * √(2 * lam / w i)) ^ 2 = 4 * (lam * ‖W₀‖ ^ 2 / (2 * w i)) := by
    rw [mul_pow, sq_sqrt (by positivity)]; field_simp; ring
  rw [abs_sub_comm, ← sqrt_sq_eq_abs, ← sqrt_sq (by positivity : 0 ≤ ‖W₀‖ * √(2 * lam / w i))]
  apply sqrt_le_sqrt
  rw [hR]; nlinarith

/-- **T1.5b (exact, `λ = 0`).** Every unregularised minimiser reproduces representable targets. -/
theorem representable_exact {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ)
    {W₀ : Params κ ρ} (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k)
    {W : Params κ ρ} (hW : IsMinOn (obj w ex 0) univ W) (i : ι) (hi : 0 < w i) (k : κ) :
    softmax (logits W (ex i).φ) k = (ex i).target k := by
  have := representable_rate hw ex hW₀ le_rfl hW i hi k
  simp only [mul_zero, zero_div, sqrt_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **T1.5b (limit).** The `λ → 0⁺` minimisers' predictions converge to representable targets. -/
theorem representable_limit {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ex : ι → Example κ ρ)
    {W₀ : Params κ ρ} (hW₀ : ∀ i, 0 < w i → ∀ k, softmax (logits W₀ (ex i).φ) k = (ex i).target k)
    (Wf : ℝ → Params κ ρ) (hWf : ∀ lam > 0, IsMinOn (obj w ex lam) univ (Wf lam)) (i : ι)
    (hi : 0 < w i) (k : κ) :
    Tendsto (fun lam => softmax (logits (Wf lam) (ex i).φ) k) (𝓝[>] 0) (𝓝 ((ex i).target k)) := by
  have hc : Tendsto (fun lam : ℝ => ‖W₀‖ * √(2 * lam / w i)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun lam : ℝ => ‖W₀‖ * √(2 * lam / w i)) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, zero_div, sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact representable_rate hw ex hW₀ (le_of_lt hlam) (hWf lam hlam) i hi k

end Representable

/-! ## T4.1b: closed-form restricted objectives give the sign conditions of T4.1 -/

/-- **T4.1b.** In the finite model of docs/T41B.md, `fMem - fIcl` is strictly increasing, non-positive
at `M = 0` and eventually positive, so a threshold diversity exists, with
`M* ≤ (2Δ/λ + c)/κ`. -/
theorem icl_mem_threshold {H Δ lam c κ₀ : ℝ} {u : ℕ → ℝ} (hΔ : 0 ≤ Δ) (hc : 0 ≤ c) (hl : 0 < lam)
    (hκ : 0 < κ₀) (hu : ∀ m, κ₀ ≤ u m) :
    ∃ Mstar : ℕ, (∀ M, Mstar < M ↔ fIcl H Δ lam c M < fMem H lam u M) ∧
      (Mstar : ℝ) ≤ (2 * Δ / lam + c) / κ₀ := by
  set X := (2 * Δ / lam + c) / κ₀
  have hX : 0 ≤ X := by positivity
  have big : ∀ M : ℕ, X < M → fIcl H Δ lam c M < fMem H lam u M := by
    intro M hM
    have hs : (M : ℝ) * κ₀ ≤ ∑ m ∈ range M, u m := by
      have := sum_le_sum fun m (_ : m ∈ range M) => hu m
      simpa [mul_comm] using this
    have : 2 * Δ / lam + c < M * κ₀ := by rwa [div_lt_iff₀ hκ] at hM
    have h2 : 2 * Δ < lam * (M * κ₀ - c) := by
      rw [div_add' _ _ _ hl.ne', div_lt_iff₀ hl] at this; linarith
    simp only [fIcl, fMem]; nlinarith
  have mono : StrictMono fun M => fMem H lam u M - fIcl H Δ lam c M := by
    refine strictMono_nat_of_lt_succ fun M => ?_
    simp only [fMem, fIcl, sum_range_succ]
    nlinarith [hu M]
  have h0 : fMem H lam u 0 ≤ fIcl H Δ lam c 0 := by
    simp only [fMem, fIcl, range_zero, sum_empty, mul_zero, add_zero]; nlinarith
  obtain ⟨Mstar, hiff⟩ := icl_vs_memo_boundary mono h0
    ⟨⌊X⌋₊ + 1, big _ (by push_cast; exact Nat.lt_floor_add_one X)⟩
  refine ⟨Mstar, hiff, ?_⟩
  have : Mstar < ⌊X⌋₊ + 1 := (hiff _).mpr (big _ (by push_cast; exact Nat.lt_floor_add_one X))
  have : Mstar ≤ ⌊X⌋₊ := by omega
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le hX)

end FiveAxioms
