import FiveAxioms.Softmax
import FiveAxioms.ExplainDefs

/-! # Locking-In, L3: logit closeness ⇒ distribution closeness; attention-mass bounds (statements: `lean/WIP/Explain.lean`). -/

open Real Finset

namespace FiveAxioms.ProvedX

variable {κ : Type*} [Fintype κ]

theorem softmax_logratio_le [Nonempty κ] {u v : κ → ℝ} {c ε : ℝ}
    (h : ∀ y, |u y - v y - c| ≤ ε) (y : κ) :
    |log (softmax u y) - log (softmax v y)| ≤ 2 * ε := by
  have hv : softmax v y = softmax (fun i => v i + c) y := (softmax_add_const v c y).symm
  rw [hv, log_softmax, log_softmax]
  have h1 : |u y - (v y + c)| ≤ ε := by have := h y; rwa [show u y - v y - c = u y - (v y + c) by ring] at this
  have h2 : |lse u - lse (fun i => v i + c)| ≤ ε :=
    abs_lse_sub_le fun i => by have := h i; rwa [show u i - v i - c = u i - (v i + c) by ring] at this
  calc |u y - lse u - (v y + c - lse fun i => v i + c)|
      = |(u y - (v y + c)) - (lse u - lse fun i => v i + c)| := by ring_nf
    _ ≤ |u y - (v y + c)| + |lse u - lse fun i => v i + c| := abs_sub _ _
    _ ≤ 2 * ε := by linarith

theorem kl_le_of_logit_close [Nonempty κ] {u v : κ → ℝ} {c ε : ℝ}
    (h : ∀ y, |u y - v y - c| ≤ ε) :
    klDiv (softmax u) (softmax v) ≤ 2 * ε := by
  unfold klDiv
  calc ∑ i, softmax u i * (log (softmax u i) - log (softmax v i))
      ≤ ∑ i, softmax u i * (2 * ε) := by
        gcongr with i
        · exact (softmax_pos u i).le
        · exact (abs_le.mp (softmax_logratio_le h i)).2
    _ = 2 * ε := by rw [← sum_mul, sum_softmax, one_mul]

theorem l1_le_of_logit_close [Nonempty κ] {u v : κ → ℝ} {c ε : ℝ}
    (h : ∀ y, |u y - v y - c| ≤ ε) :
    ∑ y, |softmax u y - softmax v y| ≤ exp (2 * ε) - 1 := by
  have key : ∀ y, |softmax u y - softmax v y| ≤ softmax v y * (exp (2 * ε) - 1) := by
    intro y
    have hl := abs_le.mp (softmax_logratio_le h y)
    have pu := softmax_pos u y; have pv := softmax_pos v y
    have up : softmax u y ≤ softmax v y * exp (2 * ε) := by
      have : log (softmax u y) ≤ log (softmax v y) + 2 * ε := by linarith [hl.2]
      calc softmax u y = exp (log (softmax u y)) := (exp_log pu).symm
        _ ≤ exp (log (softmax v y) + 2 * ε) := exp_le_exp.mpr this
        _ = softmax v y * exp (2 * ε) := by rw [exp_add, exp_log pv]
    have lo : softmax v y * exp (-(2 * ε)) ≤ softmax u y := by
      have : log (softmax v y) - 2 * ε ≤ log (softmax u y) := by linarith [hl.1]
      calc softmax v y * exp (-(2 * ε)) = exp (log (softmax v y) - 2 * ε) := by
              rw [sub_eq_add_neg, exp_add, exp_log pv]
        _ ≤ exp (log (softmax u y)) := exp_le_exp.mpr this
        _ = softmax u y := exp_log pu
    have hx : 1 - exp (-(2 * ε)) ≤ exp (2 * ε) - 1 := by
      have e1 := exp_pos (2 * ε)
      have e2 : exp (2 * ε) * exp (-(2 * ε)) = 1 := by rw [← exp_add]; simp
      nlinarith [sq_nonneg (exp (2 * ε) - 1), exp_pos (-(2 * ε))]
    rw [abs_le]; constructor <;> nlinarith
  calc ∑ y, |softmax u y - softmax v y| ≤ ∑ y, softmax v y * (exp (2 * ε) - 1) := sum_le_sum fun y _ => key y
    _ = exp (2 * ε) - 1 := by rw [← sum_mul, sum_softmax, one_mul]

theorem softmax_le_exp_sub (s : κ → ℝ) (j k : κ) : softmax s j ≤ exp (s j - s k) := by
  have : Nonempty κ := ⟨k⟩
  unfold softmax
  have hp : exp (s k) ≤ partition s := single_le_sum (f := fun i => exp (s i)) (fun i _ => (exp_pos _).le) (mem_univ k)
  rw [div_le_iff₀ (partition_pos s), exp_sub]
  calc exp (s j) = exp (s j) / exp (s k) * exp (s k) := by field_simp
    _ ≤ exp (s j) / exp (s k) * partition s := by gcongr

theorem attn_mass_bound [DecidableEq κ] (s : κ → ℝ) (k : κ) {g : ℝ}
    (h : ∀ j, j ≠ k → s j ≤ s k - g) :
    ∑ j ∈ univ.erase k, softmax s j ≤ ((Fintype.card κ : ℝ) - 1) * exp (-g) := by
  calc ∑ j ∈ univ.erase k, softmax s j ≤ ∑ _j ∈ univ.erase k, exp (-g) := by
        refine sum_le_sum fun j hj => (softmax_le_exp_sub s j k).trans (exp_le_exp.mpr ?_)
        linarith [h j (ne_of_mem_erase hj)]
    _ = ((Fintype.card κ : ℝ) - 1) * exp (-g) := by
        rw [sum_const, card_erase_of_mem (mem_univ k), nsmul_eq_mul, card_univ]
        rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩)]; simp

theorem attn_mass_bound_set [DecidableEq κ] (s : κ → ℝ) (A : Finset κ) {k : κ} (hk : k ∈ A) {g : ℝ}
    (h : ∀ j, j ∉ A → s j ≤ s k - g) :
    ∑ j ∈ univ \ A, softmax s j ≤ ((univ \ A).card : ℝ) * exp (-g) := by
  have _ := hk
  calc ∑ j ∈ univ \ A, softmax s j ≤ ∑ _j ∈ univ \ A, exp (-g) := by
        refine sum_le_sum fun j hj => (softmax_le_exp_sub s j k).trans (exp_le_exp.mpr ?_)
        linarith [h j (mem_sdiff.mp hj).2]
    _ = ((univ \ A).card : ℝ) * exp (-g) := by rw [sum_const, nsmul_eq_mul]

theorem taylor_cast (r : ℚ) (n : ℕ) : ((X.taylor r n : ℚ) : ℝ) = ∑ m ∈ range n, (r : ℝ) ^ m / m.factorial := by
  induction n with
  | zero => simp [X.taylor]
  | succ n ih => rw [X.taylor, sum_range_succ, ← ih]; push_cast; ring

theorem expInterval_sound (q : ℚ) (k n : ℕ) (hq : |q| ≤ 2 ^ k) (hn : 0 < n) :
    ((X.expLo q k n : ℚ) : ℝ) ≤ exp (q : ℝ) ∧ exp (q : ℝ) ≤ ((X.expHi q k n : ℚ) : ℝ) := by
  set r : ℚ := q / 2 ^ k with hrdef
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  have hrq : |r| ≤ 1 := by rw [hrdef, abs_div, abs_of_pos h2, div_le_one h2]; exact hq
  have hr : |(r : ℝ)| ≤ 1 := by exact_mod_cast hrq
  have hb := Real.exp_bound hr hn
  have herr : ((X.expErr r n : ℚ) : ℝ) = |(r : ℝ)| ^ n * ((n.succ : ℝ) / (n.factorial * n)) := by
    simp only [X.expErr]; push_cast; ring
  have hlo : ((X.taylor r n - X.expErr r n : ℚ) : ℝ) ≤ exp (r : ℝ) := by
    push_cast; rw [taylor_cast]; rw [herr]; linarith [(abs_le.mp hb).1]
  have hhi : exp (r : ℝ) ≤ ((X.taylor r n + X.expErr r n : ℚ) : ℝ) := by
    push_cast; rw [taylor_cast]; rw [herr]; linarith [(abs_le.mp hb).2]
  have hexp : exp (q : ℝ) = exp (r : ℝ) ^ (2 ^ k) := by
    rw [← Real.exp_natCast_mul]; congr 1; rw [hrdef]; push_cast; field_simp
  refine ⟨?_, ?_⟩
  · simp only [X.expLo]
    rw [← hrdef]
    split_ifs with h0
    · simp; exact (exp_pos _).le
    · push Not at h0
      rw [hexp]; push_cast
      exact pow_le_pow_left₀ (by exact_mod_cast h0.le) (by exact_mod_cast hlo) _
  · simp only [X.expHi]
    rw [← hrdef, hexp]; push_cast
    exact pow_le_pow_left₀ (exp_pos _).le (by exact_mod_cast hhi) _

/-- The class invariant: for `v` supported on `{s, y0}` with total mass 1, `v y0 + v s - 2 v y1 = 1`. -/
theorem attnAvg_invariant {K n : ℕ} {s y0 y1 : Fin K} (hs1 : s ≠ y1) (h01 : y0 ≠ y1) (hs0 : s ≠ y0)
    (x : Fin n → Fin K) (hx : ∀ j, x j = s ∨ x j = y0) (a : Fin n → ℝ) (ha : ∑ j, a j = 1) :
    X.attnAvg x a y0 + X.attnAvg x a s - 2 * X.attnAvg x a y1 = 1 := by
  have e : ∀ j, (if x j = y0 then (1 : ℝ) else 0) + (if x j = s then 1 else 0) - 2 * (if x j = y1 then 1 else 0) = 1 := by
    intro j; rcases hx j with h | h <;> simp [h, hs0, hs1, h01, Ne.symm hs0]
  calc X.attnAvg x a y0 + X.attnAvg x a s - 2 * X.attnAvg x a y1
      = ∑ j, a j * ((if x j = y0 then (1 : ℝ) else 0) + (if x j = s then 1 else 0) - 2 * (if x j = y1 then 1 else 0)) := by
        simp only [X.attnAvg]; rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, a j := sum_congr rfl fun j _ => by rw [e j, mul_one]
    _ = 1 := ha

theorem combo_logsoftmax {K : ℕ} (z : Fin K → ℝ) (s y0 y1 : Fin K) :
    log (softmax z y0) - log (softmax z y1) + (log (softmax z s) - log (softmax z y1)) = z y0 - z y1 + (z s - z y1) := by
  have : Nonempty (Fin K) := ⟨s⟩
  simp only [log_softmax]; ring

theorem combo_bayes {K : ℕ} {s y0 y1 : Fin K} (hs0 : s ≠ y0) (h01 : y0 ≠ y1)
    {α : ℝ} (hα : 0 < α) {Q : Fin K → ℝ} (hQ : ∀ y, 0 < Q y) (N : ℕ) :
    log (X.bayesRow α Q y0 N y0) - log (X.bayesRow α Q y0 N y1) + (log (X.bayesRow α Q y0 N s) - log (X.bayesRow α Q y0 N y1)) =
      log (N + α * Q y0) + log (α * Q s) - 2 * log (α * Q y1) := by
  have hN : (0 : ℝ) < N + α := by positivity
  have h0 : (0 : ℝ) < N + α * Q y0 := by have := hQ y0; positivity
  have h1 : 0 < α * Q y1 := mul_pos hα (hQ y1)
  have h2 : 0 < α * Q s := mul_pos hα (hQ s)
  simp only [X.bayesRow, ↓reduceIte, Ne.symm h01, hs0, zero_add]
  rw [log_div h0.ne' hN.ne', log_div h1.ne' hN.ne', log_div h2.ne' hN.ne']; ring

theorem class_lower_bound {K : ℕ} {s y0 y1 : Fin K} (hs0 : s ≠ y0) (hs1 : s ≠ y1) (h01 : y0 ≠ y1)
    {α : ℝ} (hα : 0 < α) {Q : Fin K → ℝ} (hQ : ∀ y, 0 < Q y) (A : Fin K → ℝ) (γ : ℝ)
    {n₁ n₂ : ℕ} (x₁ : Fin n₁ → Fin K) (x₂ : Fin n₂ → Fin K) (hx₁ : ∀ j, x₁ j = s ∨ x₁ j = y0) (hx₂ : ∀ j, x₂ j = s ∨ x₂ j = y0)
    (a₁ : Fin n₁ → ℝ) (a₂ : Fin n₂ → ℝ) (ha₁ : ∑ j, a₁ j = 1) (ha₂ : ∑ j, a₂ j = 1)
    (N₁ N₂ : ℕ) {δ : ℝ}
    (h₁ : ∀ y, |log (softmax (fun y => A y + γ * X.attnAvg x₁ a₁ y) y) - log (X.bayesRow α Q y0 N₁ y)| ≤ δ)
    (h₂ : ∀ y, |log (softmax (fun y => A y + γ * X.attnAvg x₂ a₂ y) y) - log (X.bayesRow α Q y0 N₂ y)| ≤ δ) :
    |log ((N₂ + α * Q y0) / (N₁ + α * Q y0))| ≤ 8 * δ := by
  set z₁ : Fin K → ℝ := fun y => A y + γ * X.attnAvg x₁ a₁ y
  set z₂ : Fin K → ℝ := fun y => A y + γ * X.attnAvg x₂ a₂ y
  have i₁ := attnAvg_invariant hs1 h01 hs0 x₁ hx₁ a₁ ha₁
  have i₂ := attnAvg_invariant hs1 h01 hs0 x₂ hx₂ a₂ ha₂
  have hz : z₁ y0 - z₁ y1 + (z₁ s - z₁ y1) = z₂ y0 - z₂ y1 + (z₂ s - z₂ y1) := by
    simp only [z₁, z₂]; linear_combination γ * i₁ - γ * i₂
  have c₁ := combo_logsoftmax z₁ s y0 y1
  have c₂ := combo_logsoftmax z₂ s y0 y1
  have b₁ := combo_bayes hs0 h01 hα hQ N₁
  have b₂ := combo_bayes hs0 h01 hα hQ N₂
  have p1 : (0 : ℝ) < N₁ + α * Q y0 := by have := hQ y0; positivity
  have p2 : (0 : ℝ) < N₂ + α * Q y0 := by have := hQ y0; positivity
  rw [log_div p2.ne' p1.ne']
  have e1 := abs_le.mp (h₁ y0); have e2 := abs_le.mp (h₁ y1); have e3 := abs_le.mp (h₁ s)
  have f1 := abs_le.mp (h₂ y0); have f2 := abs_le.mp (h₂ y1); have f3 := abs_le.mp (h₂ s)
  rw [abs_le]; constructor <;> linarith

theorem attn_congr {K T d : ℕ} (θ : X.Weights K T d) (l : Fin 2) {h h' : Fin T → Fin d → ℝ} {i : Fin T}
    (hh : ∀ j, j ≤ i → h j = h' j) (k : Fin T) : X.attn θ l h i k = X.attn θ l h' i k := by
  unfold X.attn
  split_ifs with hk
  · have hs : ∑ j' ∈ univ.filter (· ≤ i), exp (X.score θ l (h i) (h j')) =
        ∑ j' ∈ univ.filter (· ≤ i), exp (X.score θ l (h' i) (h' j')) :=
      sum_congr rfl fun j' hj' => by rw [hh i le_rfl, hh j' (mem_filter.mp hj').2]
    rw [hs, hh i le_rfl, hh k hk]
  · rfl

theorem layer_congr {K T d : ℕ} (θ : X.Weights K T d) (l : Fin 2) {h h' : Fin T → Fin d → ℝ} {i : Fin T}
    (hh : ∀ j, j ≤ i → h j = h' j) : ∀ j, j ≤ i → X.layer θ l h j = X.layer θ l h' j := by
  intro j hj; funext b
  have e : ∀ k, X.attn θ l h j k * X.vm (X.vm (h k) (θ.Wv l)) (θ.Wo l) b =
      X.attn θ l h' j k * X.vm (X.vm (h' k) (θ.Wv l)) (θ.Wo l) b := by
    intro k
    by_cases hk : k ≤ j
    · rw [attn_congr θ l (fun j' hj' => hh j' (hj'.trans hj)) k, hh k (hk.trans hj)]
    · simp [X.attn, hk]
  simp only [X.layer]
  rw [hh j hj, sum_congr rfl fun k _ => e k]

theorem logits_causal {K T d : ℕ} (θ : X.Weights K T d) (c c' : Fin T → Fin K) (i : Fin T) (h : ∀ j, j ≤ i → c j = c' j) :
    X.logits θ c i = X.logits θ c' i := by
  have h0e : ∀ j, j ≤ i → X.h0 θ c j = X.h0 θ c' j := fun j hj => by funext a; simp [X.h0, h j hj]
  have l1 := layer_congr θ 0 h0e
  have l2 := layer_congr θ 1 l1
  funext y; simp only [X.logits]; rw [l2 i le_rfl]

/-! ## LayerNorm infrastructure -/

theorem invSqrt_enclose {v lo hi : ℝ} (hv : 0 < v) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (h1 : lo ^ 2 * v ≤ 1) (h2 : 1 ≤ hi ^ 2 * v) :
    lo ≤ 1 / Real.sqrt v ∧ 1 / Real.sqrt v ≤ hi := by
  have _ := hlo
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · nlinarith [sq_nonneg (lo * Real.sqrt v - 1), mul_nonneg hlo hs.le]
  · nlinarith [sq_nonneg (hi * Real.sqrt v - 1), mul_nonneg hhi hs.le]

theorem nrm_eq_norm {n : ℕ} (f : Fin n → ℝ) : X.nrm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]; simp [X.nrm, Real.norm_eq_abs, sq_abs]

theorem nrm_nonneg {n : ℕ} (f : Fin n → ℝ) : 0 ≤ X.nrm f := Real.sqrt_nonneg _

theorem nrm_sq {n : ℕ} (f : Fin n → ℝ) : X.nrm f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem nrm_add_le {n : ℕ} (f g : Fin n → ℝ) : X.nrm (fun i => f i + g i) ≤ X.nrm f + X.nrm g := by
  rw [nrm_eq_norm, nrm_eq_norm, nrm_eq_norm]
  have : (WithLp.toLp 2 (fun i => f i + g i) : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 f + WithLp.toLp 2 g := rfl
  rw [this]; exact norm_add_le _ _

theorem nrm_smul {n : ℕ} (c : ℝ) (f : Fin n → ℝ) : X.nrm (fun i => c * f i) = |c| * X.nrm f := by
  simp only [X.nrm, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem nrm_mono {n : ℕ} {f g : Fin n → ℝ} (h : ∀ i, |f i| ≤ |g i|) : X.nrm f ≤ X.nrm g :=
  Real.sqrt_le_sqrt (sum_le_sum fun i _ => by rw [← sq_abs, ← sq_abs (g i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2)

theorem nrm_mul_le {n : ℕ} (γ v : Fin n → ℝ) {g : ℝ} (hg : ∀ i, |γ i| ≤ g) :
    X.nrm (fun i => γ i * v i) ≤ g * X.nrm v := by
  have hg0 : ∀ i, 0 ≤ g := fun _i => (abs_nonneg _).trans (hg _i)
  calc X.nrm (fun i => γ i * v i) ≤ X.nrm (fun i => g * v i) :=
        nrm_mono fun i => by rw [abs_mul, abs_mul, abs_of_nonneg (hg0 i)]; exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
    _ ≤ g * X.nrm v := by
        rw [nrm_smul]
        rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨_i⟩⟩
        · simp [X.nrm]
        · rw [abs_of_nonneg (hg0 _i)]

theorem cent_add {n : ℕ} (x r : Fin n → ℝ) : X.cent (fun j => x j + r j) = fun i => X.cent x i + X.cent r i := by
  funext i; simp only [X.cent, X.mean, sum_add_distrib, add_div]; ring

/-- Centring is a projection: it does not increase the norm. -/
theorem nrm_cent_le {n : ℕ} (r : Fin n → ℝ) : X.nrm (X.cent r) ≤ X.nrm r := by
  apply Real.sqrt_le_sqrt
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ i, X.cent r i ^ 2 = ∑ i, r i ^ 2 - n * X.mean r ^ 2 := by
    have hm : ∑ i, r i = n * X.mean r := by simp only [X.mean]; field_simp
    simp only [X.cent, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm]; ring
  rw [e]; nlinarith [sq_nonneg (X.mean r)]

theorem sqrt_sq_add_sub_le {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    |Real.sqrt (a ^ 2 + e) - Real.sqrt (b ^ 2 + e)| ≤ |a - b| := by
  have hA := Real.sqrt_nonneg (a ^ 2 + e); have hB := Real.sqrt_nonneg (b ^ 2 + e)
  have sa : Real.sqrt (a ^ 2 + e) ^ 2 = a ^ 2 + e := Real.sq_sqrt (by positivity)
  have sb : Real.sqrt (b ^ 2 + e) ^ 2 = b ^ 2 + e := Real.sq_sqrt (by positivity)
  have la : a ≤ Real.sqrt (a ^ 2 + e) := Real.le_sqrt_of_sq_le (by linarith)
  have lb : b ≤ Real.sqrt (b ^ 2 + e) := Real.le_sqrt_of_sq_le (by linarith)
  rw [abs_le]; constructor <;> cases abs_cases (a - b) <;> nlinarith

theorem ln0_perturb {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps) (x r : Fin n → ℝ) {ρ σ : ℝ}
    (hr : X.nrm r ≤ ρ) (hσ : σ ≤ X.sig eps x) (hgap : ρ / Real.sqrt n < σ) :
    X.nrm (fun i => X.ln0 eps (fun j => x j + r j) i - X.ln0 eps x i) ≤ 2 * ρ / (σ - ρ / Real.sqrt n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  set y := X.cent x; set sv := X.cent r
  have hρ : 0 ≤ ρ := (nrm_nonneg r).trans hr
  have hs_le : X.nrm sv ≤ ρ := (nrm_cent_le r).trans hr
  set σx := X.sig eps x; set σy := X.sig eps (fun j => x j + r j)
  have hcy : X.cent (fun j => x j + r j) = fun i => y i + sv i := cent_add x r
  -- σ as sqrt of (‖·‖/√n)² + eps
  have hsig : ∀ z : Fin n → ℝ, X.sig eps z = Real.sqrt ((X.nrm (X.cent z) / Real.sqrt n) ^ 2 + eps) := by
    intro z; simp only [X.sig, div_pow, hsn2]
  have hdiff : |σy - σx| ≤ X.nrm sv / Real.sqrt n := by
    rw [show σy = _ from hsig _, show σx = _ from hsig _, hcy]
    refine (sqrt_sq_add_sub_le (div_nonneg (nrm_nonneg _) hsn.le) (div_nonneg (nrm_nonneg _) hsn.le) heps.le).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hsn]
    apply div_le_div_of_nonneg_right _ hsn.le
    have t1 := nrm_add_le y sv
    have t2 : X.nrm y ≤ X.nrm (fun i => y i + sv i) + X.nrm sv := by
      have := nrm_add_le (fun i => y i + sv i) (fun i => -sv i)
      have hneg : X.nrm (fun i => -sv i) = X.nrm sv := by
        have := nrm_smul (-1) sv; simp only [neg_one_mul, abs_neg, abs_one, one_mul] at this; exact this
      simp only [add_neg_cancel_right] at this; linarith
    rw [abs_le]; constructor <;> linarith
  have hgap' : 0 < σ - ρ / Real.sqrt n := by linarith
  have hσy : σ - ρ / Real.sqrt n ≤ σy := by
    have : X.nrm sv / Real.sqrt n ≤ ρ / Real.sqrt n := div_le_div_of_nonneg_right hs_le hsn.le
    have := (abs_le.mp hdiff).1; linarith
  have hσypos : 0 < σy := hgap'.trans_le hσy
  have hσxpos : 0 < σx := (hgap'.trans_le (by linarith [div_nonneg hρ hsn.le])).trans_le hσ
  have hy : X.nrm y ≤ Real.sqrt n * σx := by
    have h1 : X.nrm y ^ 2 / n ≤ σx ^ 2 := by
      simp only [σx, X.sig]; rw [Real.sq_sqrt (by positivity)]; linarith
    have h2 : X.nrm y ^ 2 ≤ (Real.sqrt n * σx) ^ 2 := by rw [mul_pow, hsn2]; rwa [div_le_iff₀ hn', mul_comm] at h1
    nlinarith [nrm_nonneg y, mul_pos hsn hσxpos]
  -- decomposition
  have hdec : (fun i => X.ln0 eps (fun j => x j + r j) i - X.ln0 eps x i) =
      fun i => (1 / σy) * sv i + (1 / σy - 1 / σx) * y i := by
    have h1 := hσypos.ne'; have h2 := hσxpos.ne'
    funext i; simp only [X.ln0, hcy]
    change (y i + sv i) / σy - y i / σx = _
    field_simp; ring
  rw [hdec]
  calc X.nrm (fun i => (1 / σy) * sv i + (1 / σy - 1 / σx) * y i)
      ≤ X.nrm (fun i => (1 / σy) * sv i) + X.nrm (fun i => (1 / σy - 1 / σx) * y i) := nrm_add_le _ _
    _ = X.nrm sv / σy + |σx - σy| / (σx * σy) * X.nrm y := by
        rw [nrm_smul, nrm_smul, abs_of_pos (by positivity : (0:ℝ) < 1 / σy)]
        have : 1 / σy - 1 / σx = (σx - σy) / (σx * σy) := by field_simp
        rw [this, abs_div, abs_of_pos (mul_pos hσxpos hσypos)]; ring
    _ ≤ X.nrm sv / σy + (X.nrm sv / Real.sqrt n) / (σx * σy) * (Real.sqrt n * σx) := by
        have hd' : |σx - σy| ≤ X.nrm sv / Real.sqrt n := by rw [abs_sub_comm]; exact hdiff
        have hp : 0 < σx * σy := mul_pos hσxpos hσypos
        have := div_le_div_of_nonneg_right hd' hp.le
        have := mul_le_mul this hy (nrm_nonneg y) (div_nonneg (div_nonneg (nrm_nonneg _) hsn.le) hp.le)
        linarith
    _ = 2 * X.nrm sv / σy := by field_simp; ring
    _ ≤ 2 * ρ / (σ - ρ / Real.sqrt n) := by
        apply div_le_div₀ (by positivity) (by linarith) hgap' hσy

/-! ## L12 generic: Hellinger transfer -/

/-- Pointwise: logit closeness bounds the squared Hellinger sum of one context. -/
theorem hell_ctx_le {κ : Type*} [Fintype κ] [Nonempty κ] {u v : κ → ℝ} {c ε : ℝ} (_hε : 0 ≤ ε) (h : ∀ y, |u y - v y - c| ≤ ε) :
    ∑ y, (Real.sqrt (softmax u y) - Real.sqrt (softmax v y)) ^ 2 ≤ (Real.exp ε - 1) ^ 2 := by
  have key : ∀ y, (Real.sqrt (softmax u y) - Real.sqrt (softmax v y)) ^ 2 ≤ softmax v y * (Real.exp ε - 1) ^ 2 := by
    intro y
    have pu := softmax_pos u y; have pv := softmax_pos v y
    have hl := abs_le.mp (softmax_logratio_le h y)
    set t := Real.sqrt (softmax u y / softmax v y)
    have ht : Real.sqrt (softmax u y) = t * Real.sqrt (softmax v y) := by
      rw [← Real.sqrt_mul (div_pos pu pv).le, div_mul_cancel₀ _ pv.ne']
    have hlogt : |Real.log (softmax u y / softmax v y)| ≤ 2 * ε := by
      rw [Real.log_div pu.ne' pv.ne']; exact abs_le.mpr hl
    have tpos : 0 < t := Real.sqrt_pos.mpr (div_pos pu pv)
    have hlog2 : Real.log t = Real.log (softmax u y / softmax v y) / 2 := by
      rw [Real.log_sqrt (div_pos pu pv).le]
    have tlo : Real.exp (-ε) ≤ t := by
      rw [← Real.exp_log tpos]; apply Real.exp_le_exp.mpr; rw [hlog2]; linarith [(abs_le.mp hlogt).1]
    have thi : t ≤ Real.exp ε := by
      rw [← Real.exp_log tpos]; apply Real.exp_le_exp.mpr; rw [hlog2]; linarith [(abs_le.mp hlogt).2]
    have e1 : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
      have := Real.add_one_le_exp ε; have := Real.add_one_le_exp (-ε)
      have hm : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos ε, Real.exp_pos (-ε)]
    have hsq : Real.sqrt (softmax v y) ^ 2 = softmax v y := Real.sq_sqrt pv.le
    have habs : |t - 1| ≤ Real.exp ε - 1 := by rw [abs_le]; constructor <;> linarith
    calc (Real.sqrt (softmax u y) - Real.sqrt (softmax v y)) ^ 2 = (t - 1) ^ 2 * Real.sqrt (softmax v y) ^ 2 := by rw [ht]; ring
      _ = softmax v y * |t - 1| ^ 2 := by rw [hsq, sq_abs]; ring
      _ ≤ softmax v y * (Real.exp ε - 1) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ pv.le
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc _ ≤ ∑ y, softmax v y * (Real.exp ε - 1) ^ 2 := sum_le_sum fun y _ => key y
    _ = (Real.exp ε - 1) ^ 2 := by rw [← sum_mul, sum_softmax, one_mul]

/-- Square-root embedding of a family of distributions into Euclidean space. -/
noncomputable def sqv {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => Real.sqrt (F p.1 p.2))

theorem sqv_dist_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (F G : ι → κ → ℝ) :
    ‖sqv F - sqv G‖ ^ 2 = ∑ c, ∑ y, (Real.sqrt (F c y) - Real.sqrt (G c y)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← Fintype.sum_prod_type']
  simp [sqv, Real.norm_eq_abs, sq_abs]

theorem sqrt_hS {ι κ : Type*} [Fintype ι] [Fintype κ] (F G : ι → κ → ℝ) :
    Real.sqrt (X.hS F G) = ‖sqv F - sqv G‖ / Real.sqrt (2 * Fintype.card ι) := by
  rw [X.hS, ← sqv_dist_sq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem abs_norm_sub_sub_le {E : Type*} [NormedAddCommGroup E] (a b c : E) : |‖a - b‖ - ‖a - c‖| ≤ ‖b - c‖ := by
  have h := abs_norm_sub_norm_le (a - b) (a - c)
  have e : a - b - (a - c) = c - b := by abel
  rw [e, norm_sub_rev c b] at h; exact h

theorem hellinger_transfer {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (pstar : ι → κ → ℝ)
    (u v : ι → κ → ℝ) (c0 : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ c y, |u c y - v c y - c0 c| ≤ ε) :
    |Real.sqrt (X.hS pstar (fun c => softmax (u c))) - Real.sqrt (X.hS pstar (fun c => softmax (v c)))| ≤ (Real.exp ε - 1) / Real.sqrt 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hexp : 0 ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  have hBC : ‖sqv (fun c => softmax (u c)) - sqv (fun c => softmax (v c))‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (Real.exp ε - 1) ^ 2 := by
    rw [sqv_dist_sq]
    calc _ ≤ ∑ _c : ι, (Real.exp ε - 1) ^ 2 := sum_le_sum fun c _ => hell_ctx_le hε (h c)
      _ = (Fintype.card ι : ℝ) * (Real.exp ε - 1) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hBC' : ‖sqv (fun c => softmax (u c)) - sqv (fun c => softmax (v c))‖ ≤ Real.sqrt (Fintype.card ι) * (Real.exp ε - 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hexp, ← Real.sqrt_mul hN.le]
    exact Real.sqrt_le_sqrt hBC
  have tri := abs_norm_sub_sub_le (sqv pstar) (sqv (fun c => softmax (u c))) (sqv (fun c => softmax (v c)))
  rw [sqrt_hS, sqrt_hS, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc _ ≤ Real.sqrt (Fintype.card ι) * (Real.exp ε - 1) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right (tri.trans hBC') (Real.sqrt_nonneg 2)
    _ = (Real.exp ε - 1) * (Real.sqrt 2 * Real.sqrt (Fintype.card ι)) := by ring

/-! ## L7 algebraic core -/

theorem matched_mass_closed_form {n : ℕ} (S : Finset (Fin n)) (β : ℝ) (p : Fin n → ℝ) :
    ∑ j ∈ S, softmax (fun j => (if j ∈ S then β else 0) + p j) j =
      Real.exp β * (∑ j ∈ S, Real.exp (p j)) / (Real.exp β * (∑ j ∈ S, Real.exp (p j)) + ∑ j ∈ Sᶜ, Real.exp (p j)) := by
  have hZ : (∑ j, Real.exp ((if j ∈ S then β else 0) + p j)) =
      Real.exp β * (∑ j ∈ S, Real.exp (p j)) + ∑ j ∈ Sᶜ, Real.exp (p j) := by
    rw [← sum_add_sum_compl S, mul_sum]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [hj, Real.exp_add]
    · exact sum_congr rfl fun j hj => by simp [mem_compl.mp hj]
  simp only [softmax, partition, hZ, ← sum_div]
  congr 1; rw [mul_sum]; exact sum_congr rfl fun j hj => by simp [hj, Real.exp_add]

theorem matched_mass_mono {a b β β' : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : β ≤ β') :
    Real.exp β * a / (Real.exp β * a + b) ≤ Real.exp β' * a / (Real.exp β' * a + b) := by
  have e1 := Real.exp_pos β; have e2 := Real.exp_pos β'; have e3 := Real.exp_le_exp.mpr h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha.le hb) (sub_nonneg.mpr e3)]

/-! ## L4a interval soundness -/

theorem iv_mem_add {P : ℕ} {x y : ℝ} {I J : X.Iv} (hx : X.Iv.mem P x I) (hy : X.Iv.mem P y J) : X.Iv.mem P (x + y) (I.add J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [X.Iv.mem, X.Iv.add, Int.cast_add, add_div]; constructor <;> linarith

theorem fdivP_le (P : ℕ) (m : ℤ) : ((X.fdivP P m : ℤ) : ℝ) ≤ (m : ℝ) / 2 ^ P := by
  have hq : (2 ^ P : ℤ) ≠ 0 := by positivity
  have h : X.fdivP P m * 2 ^ P ≤ m := Int.ediv_mul_le m hq
  rw [le_div_iff₀ (by positivity)]; exact_mod_cast h

theorem le_cdivP (P : ℕ) (m : ℤ) : (m : ℝ) / 2 ^ P ≤ ((X.cdivP P m : ℤ) : ℝ) := by
  have hq : (2 ^ P : ℤ) ≠ 0 := by positivity
  have h : (-m) / 2 ^ P * 2 ^ P ≤ -m := Int.ediv_mul_le (-m) hq
  have h' : m ≤ X.cdivP P m * 2 ^ P := by simp only [X.cdivP]; linarith
  rw [div_le_iff₀ (by positivity)]; exact_mod_cast h'

theorem lin_ge_min {k t a b : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : min (k * a) (k * b) ≤ k * t := by
  rcases le_total 0 k with hk | hk
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hk)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hk)

theorem lin_le_max {k t a b : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : k * t ≤ max (k * a) (k * b) := by
  rcases le_total 0 k with hk | hk
  · exact (mul_le_mul_of_nonneg_left h2 hk).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h1 hk).trans (le_max_left _ _)

/-- Bilinear corner bounds. -/
theorem mul_corners {x y a b c d : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have l1 := @lin_ge_min y x a b hx1 hx2; have u1 := @lin_le_max y x a b hx1 hx2
  have la := @lin_ge_min a y c d hy1 hy2; have lb := @lin_ge_min b y c d hy1 hy2
  have ua := @lin_le_max a y c d hy1 hy2; have ub := @lin_le_max b y c d hy1 hy2
  rw [mul_comm y x, mul_comm y a, mul_comm y b] at l1 u1
  constructor
  · calc _ ≤ min (a * y) (b * y) := min_le_min la lb
      _ ≤ x * y := l1
  · calc x * y ≤ max (a * y) (b * y) := u1
      _ ≤ _ := max_le_max ua ub

theorem iv_mem_mul {P : ℕ} {x y : ℝ} {I J : X.Iv} (hx : X.Iv.mem P x I) (hy : X.Iv.mem P y J) : X.Iv.mem P (x * y) (X.Iv.mul P I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set q : ℝ := 2 ^ P
  have a1 : (I.lo : ℝ) ≤ x * q := by rwa [div_le_iff₀ hp] at h1
  have a2 : x * q ≤ (I.hi : ℝ) := by rwa [le_div_iff₀ hp] at h2
  have a3 : (J.lo : ℝ) ≤ y * q := by rwa [div_le_iff₀ hp] at h3
  have a4 : y * q ≤ (J.hi : ℝ) := by rwa [le_div_iff₀ hp] at h4
  obtain ⟨c1, c2⟩ := mul_corners a1 a2 a3 a4
  have e : x * q * (y * q) = x * y * q * q := by ring
  rw [e] at c1 c2
  simp only [X.Iv.mem, X.Iv.mul]
  constructor
  · refine (div_le_div_of_nonneg_right (fdivP_le P _) hp.le).trans ?_
    rw [div_div, div_le_iff₀ (by positivity)]; push_cast; linarith
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivP P _) hp.le)
    rw [div_div, le_div_iff₀ (by positivity)]; push_cast; linarith

theorem iv_mem_dot {P : ℕ} (xs ys : List ℝ) (Is Js : List X.Iv) (hl : xs.length = Is.length) (hl' : ys.length = Js.length)
    (hx : ∀ k (h : k < xs.length), X.Iv.mem P (xs.get ⟨k, h⟩) (Is.get ⟨k, hl ▸ h⟩))
    (hy : ∀ k (h : k < ys.length), X.Iv.mem P (ys.get ⟨k, h⟩) (Js.get ⟨k, hl' ▸ h⟩)) :
    X.Iv.mem P (List.sum (List.zipWith (· * ·) xs ys)) (X.Iv.dot P Is Js) := by
  induction xs generalizing ys Is Js with
  | nil => cases Is <;> cases Js <;> simp [X.Iv.dot, X.Iv.mem] at * <;> simp_all
  | cons x xs ih =>
    cases Is with
    | nil => simp at hl
    | cons I Is =>
      cases ys with
      | nil =>
        cases Js with
        | nil => simp [X.Iv.dot, X.Iv.mem]
        | cons _ _ => simp at hl'
      | cons y ys =>
        cases Js with
        | nil => simp at hl'
        | cons J Js =>
          simp only [List.zipWith_cons_cons, List.sum_cons, X.Iv.dot]
          refine iv_mem_add (iv_mem_mul (hx 0 (by simp)) (hy 0 (by simp))) ?_
          exact ih ys Is Js (by simpa using hl) (by simpa using hl')
            (fun k h => by simpa using hx (k + 1) (by simpa using h)) (fun k h => by simpa using hy (k + 1) (by simpa using h))

/-! ## A8: soundness of the layer-1 leak certificate -/

theorem ivQ_mem (P : ℕ) (n den : ℤ) (hden : 0 < den) : X.Iv.mem P ((n : ℝ) / den) (X.ivQ P n den) := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : n * 2 ^ P / den * den ≤ n * 2 ^ P := Int.ediv_mul_le _ hden.ne'
  have h2 : (-(n * 2 ^ P)) / den * den ≤ -(n * 2 ^ P) := Int.ediv_mul_le _ hden.ne'
  simp only [X.Iv.mem, X.ivQ]
  constructor
  · rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ hd]
    have : ((n * 2 ^ P / den * den : ℤ) : ℝ) ≤ ((n * 2 ^ P : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  · rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hd]
    have : (((-(n * 2 ^ P)) / den * den : ℤ) : ℝ) ≤ ((-(n * 2 ^ P) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this ⊢; linarith

theorem list_sum_ofFn_int {n : ℕ} (f : Fin n → ℤ) : ((List.ofFn f).sum : ℝ) = ∑ i, (f i : ℝ) := by
  rw [List.sum_ofFn]; push_cast; rfl

variable {K T d : ℕ}

/-- The LN input of the denoted weights, centred, equals `Y / (d·2^sx)`. -/
theorem cent_eq (D : X.L1Data K T d) (hd : 0 < d) (t : Fin K) (k : Fin T)
    (hx : D.xs t k = (List.ofFn fun f => D.eI t f + D.pI k f).sum) (e : Fin d) :
    X.cent (fun f => ((D.θ.E t f : ℚ) : ℝ) + ((D.θ.P k f : ℚ) : ℝ)) e = (D.Y t k e : ℝ) / ((d : ℤ) * 2 ^ D.sx : ℤ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [X.cent, X.mean, X.L1Data.θ, X.L1Data.Y, hx, List.sum_ofFn]
  push_cast
  rw [show (∑ x, ((D.eI t x : ℝ) / 2 ^ D.sx + (D.pI k x : ℝ) / 2 ^ D.sx)) = (∑ x, ((D.eI t x : ℝ) + D.pI k x)) / 2 ^ D.sx by
    rw [sum_div]; exact sum_congr rfl fun _ _ => by ring]
  field_simp

theorem nrm_cent_sq (D : X.L1Data K T d) (hd : 0 < d) (t : Fin K) (k : Fin T)
    (hx : D.xs t k = (List.ofFn fun f => D.eI t f + D.pI k f).sum) :
    X.nrm (X.cent (fun f => ((D.θ.E t f : ℚ) : ℝ) + ((D.θ.P k f : ℚ) : ℝ))) ^ 2 / d + X.lnEps =
      (D.vnum t k : ℝ) / D.vden := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [nrm_sq]
  simp only [cent_eq D hd t k hx, X.L1Data.vnum, X.L1Data.vden, X.lnEps, List.sum_ofFn]
  push_cast
  simp only [div_pow, ← sum_div]
  field_simp
  ring

theorem u_mem (D : X.L1Data K T d) (hd : 0 < d) (t : Fin K) (k : Fin T) (h : D.chkVec t k = true) (e : Fin d) :
    X.Iv.mem D.prec (D.θ.u t k e) (D.uIv t k e) := by
  simp only [X.L1Data.chkVec, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hx, h0⟩, h1⟩, h2⟩, -⟩, -⟩, -⟩ := h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ D.prec := by positivity
  have hden : (0 : ℝ) < D.vden := by simp only [X.L1Data.vden]; push_cast; positivity
  have hnum : (0 : ℝ) < D.vnum t k := by
    have := nrm_cent_sq D hd t k hx
    have hpos : 0 < X.nrm (X.cent (fun f => ((D.θ.E t f : ℚ) : ℝ) + ((D.θ.P k f : ℚ) : ℝ))) ^ 2 / d + X.lnEps := by
      have : (0 : ℝ) < X.lnEps := by simp [X.lnEps]
      positivity
    rw [this] at hpos; exact (div_pos_iff_of_pos_right hden).mp hpos
  set x : Fin d → ℝ := fun f => ((D.θ.E t f : ℚ) : ℝ) + ((D.θ.P k f : ℚ) : ℝ)
  have hv : X.sig X.lnEps x = Real.sqrt ((D.vnum t k : ℝ) / D.vden) := by rw [X.sig, nrm_cent_sq D hd t k hx]
  -- 1/sig ∈ [rlo, rlo+1] / 2^prec
  have hr : X.Iv.mem D.prec (1 / X.sig X.lnEps x) ⟨D.rlo t k, D.rlo t k + 1⟩ := by
    rw [hv]
    have hvpos : (0 : ℝ) < (D.vnum t k : ℝ) / D.vden := div_pos hnum hden
    have r0 : (0 : ℝ) ≤ (D.rlo t k : ℝ) := by exact_mod_cast h0
    obtain ⟨a, b⟩ := invSqrt_enclose (lo := (D.rlo t k : ℝ) / 2 ^ D.prec) (hi := ((D.rlo t k : ℝ) + 1) / 2 ^ D.prec) hvpos
      (div_nonneg r0 hp.le) (div_nonneg (by linarith) hp.le)
      (by
        rw [div_pow, div_mul_div_comm, div_le_one (by positivity)]
        have : ((D.rlo t k ^ 2 * D.vnum t k : ℤ) : ℝ) ≤ ((2 ^ (2 * D.prec) * D.vden : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at this; rw [pow_mul, show ((2:ℝ) ^ 2) ^ D.prec = (2 ^ D.prec) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]] at this; linarith)
      (by
        rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
        have : ((2 ^ (2 * D.prec) * D.vden : ℤ) : ℝ) ≤ (((D.rlo t k + 1) ^ 2 * D.vnum t k : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at this; rw [pow_mul, show ((2:ℝ) ^ 2) ^ D.prec = (2 ^ D.prec) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]] at this; linarith)
    exact ⟨a, by push_cast; exact b⟩
  have hg := ivQ_mem D.prec (D.gI e) (2 ^ D.sg) (by positivity)
  have hy := ivQ_mem D.prec (D.Y t k e) ((d : ℤ) * 2 ^ D.sx) (by positivity)
  have hb := ivQ_mem D.prec (D.bI e) (2 ^ D.sb) (by positivity)
  have hm := iv_mem_add (iv_mem_mul (iv_mem_mul hg hy) hr) hb
  have heq : D.θ.u t k e = (D.gI e : ℝ) / ((2 ^ D.sg : ℤ) : ℝ) * ((D.Y t k e : ℝ) / (((d : ℤ) * 2 ^ D.sx : ℤ) : ℝ)) *
      (1 / X.sig X.lnEps x) + (D.bI e : ℝ) / ((2 ^ D.sb : ℤ) : ℝ) := by
    simp only [X.L1W.u, X.ln0, ← cent_eq D hd t k hx e, x]
    simp only [X.L1Data.θ]; push_cast; ring
  rw [heq]; exact hm


theorem iv_mem_dotFin {P : ℕ} : ∀ {n : ℕ} (x y : Fin n → ℝ) (I J : Fin n → X.Iv),
    (∀ f, X.Iv.mem P (x f) (I f)) → (∀ f, X.Iv.mem P (y f) (J f)) →
    X.Iv.mem P (∑ f, x f * y f) (X.Iv.dot P (List.ofFn I) (List.ofFn J))
  | 0, _, _, _, _, _, _ => by simp [X.Iv.dot, X.Iv.mem]
  | n + 1, x, y, I, J, hx, hy => by
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    exact iv_mem_add (iv_mem_mul (hx 0) (hy 0)) (iv_mem_dotFin _ _ _ _ (fun f => hx f.succ) (fun f => hy f.succ))

theorem chkVec_parts (D : X.L1Data K T d) (t : Fin K) (k : Fin T) (h : D.chkVec t k = true) :
    D.ul t k = List.ofFn (D.uIv t k) ∧
    D.ql t k = (List.ofFn fun f => X.Iv.dot D.prec (D.ul t k) (D.qC f)) ∧
    D.kl t k = (List.ofFn fun f => X.Iv.dot D.prec (D.ul t k) (D.kC f)) := by
  simp only [X.L1Data.chkVec, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem chkCols_parts (D : X.L1Data K T d) (h : D.chkCols = true) (f : Fin d) : D.qC f = D.qCol f ∧ D.kC f = D.kCol f := by
  simp only [X.L1Data.chkCols, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h f

theorem wmem (P : ℕ) (n : ℤ) (s : ℕ) : X.Iv.mem P (((n : ℚ) / 2 ^ s : ℚ) : ℝ) (X.ivQ P n (2 ^ s)) := by
  have := ivQ_mem P n (2 ^ s) (by positivity)
  push_cast at this ⊢; exact this

theorem q_mem (D : X.L1Data K T d) (hd : 0 < d) (hc : D.chkCols = true) (t : Fin K) (k : Fin T) (h : D.chkVec t k = true) (f : Fin d) :
    X.Iv.mem D.prec (X.vm (D.θ.u t k) D.θ.Wq f) (X.Iv.dot D.prec (D.ul t k) (D.qC f)) := by
  rw [(chkVec_parts D t k h).1, (chkCols_parts D hc f).1, X.L1Data.qCol]
  exact iv_mem_dotFin _ _ _ _ (fun e => u_mem D hd t k h e) (fun a => wmem _ _ _)

theorem k_mem (D : X.L1Data K T d) (hd : 0 < d) (hc : D.chkCols = true) (t : Fin K) (k : Fin T) (h : D.chkVec t k = true) (f : Fin d) :
    X.Iv.mem D.prec (X.vm (D.θ.u t k) D.θ.Wk f) (X.Iv.dot D.prec (D.ul t k) (D.kC f)) := by
  rw [(chkVec_parts D t k h).1, (chkCols_parts D hc f).2, X.L1Data.kCol]
  exact iv_mem_dotFin _ _ _ _ (fun e => u_mem D hd t k h e) (fun a => wmem _ _ _)

/-- The real score lies in the checker's score interval, scaled by `sd = √d`. -/
theorem score_mem (D : X.L1Data K T d) (hd : 0 < d) (hsd : 0 < D.sd) (hsq : ((D.sd : ℕ) : ℝ) ^ 2 = d) (hc : D.chkCols = true)
    (hvec : ∀ t k, D.chkVec t k = true) (b : Fin K) (i : Fin T) (t : Fin K) (k : Fin T) :
    ((D.sIv b i t k).lo : ℝ) / (2 ^ D.prec * D.sd) ≤ D.θ.score b i t k ∧
      D.θ.score b i t k ≤ ((D.sIv b i t k).hi : ℝ) / (2 ^ D.prec * D.sd) := by
  have hm := iv_mem_dotFin (P := D.prec) _ _ _ _ (q_mem D hd hc b i (hvec b i)) (k_mem D hd hc t k (hvec t k))
  have hs : Real.sqrt d = D.sd := by rw [← hsq, Real.sqrt_sq (by positivity)]
  have hsd' : (0 : ℝ) < D.sd := by exact_mod_cast hsd
  rw [← (chkVec_parts D b i (hvec b i)).2.1, ← (chkVec_parts D t k (hvec t k)).2.2] at hm
  obtain ⟨h1, h2⟩ := hm
  simp only [X.L1W.score, hs, X.L1Data.sIv]
  rw [← div_div, ← div_div]
  exact ⟨div_le_div_of_nonneg_right h1 hsd'.le, div_le_div_of_nonneg_right h2 hsd'.le⟩

theorem le_cdiv (num den : ℤ) (hden : 0 < den) : (num : ℝ) / den ≤ ((Int.neg ((-num) / den) : ℤ) : ℝ) := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have h := Int.ediv_mul_le (-num) hden.ne'
  have h' : (((-num) / den : ℤ) : ℝ) * den ≤ -(num : ℝ) := by exact_mod_cast h
  change (num : ℝ) / den ≤ ((-((-num) / den) : ℤ) : ℝ)
  push_cast
  rw [div_le_iff₀ hd]; linarith

theorem termInt_sound (Dn Y : ℤ) (hD : 0 < Dn) (hY : 0 ≤ Y) :
    Real.exp (-((Y : ℝ) / Dn)) ≤ (X.termInt Dn Y : ℝ) / 2 ^ 30 := by
  have hd : (0 : ℝ) < Dn := by exact_mod_cast hD
  set y : ℝ := Y / Dn with hy
  have y0 : 0 ≤ y := div_nonneg (by exact_mod_cast hY) hd.le
  have hT := Real.sum_le_exp_of_nonneg y0 9
  set T8 := ∑ i ∈ range 9, y ^ i / (i.factorial : ℝ) with hT8
  have T8pos : 0 < T8 := by
    have : (1 : ℝ) ≤ T8 := by
      rw [hT8]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]
      have := y0
      linarith [show 0 ≤ y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 + y ^ 8 / 40320 by positivity]
    linarith
  have hden : ((40320 * Dn ^ 8 + 40320 * Y * Dn ^ 7 + 20160 * Y ^ 2 * Dn ^ 6 + 6720 * Y ^ 3 * Dn ^ 5 + 1680 * Y ^ 4 * Dn ^ 4 +
      336 * Y ^ 5 * Dn ^ 3 + 56 * Y ^ 6 * Dn ^ 2 + 8 * Y ^ 7 * Dn + Y ^ 8 : ℤ) : ℝ) = 40320 * (Dn : ℝ) ^ 8 * T8 := by
    rw [hT8, hy]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; field_simp; ring
  have hc := le_cdiv (40320 * Dn ^ 8 * 2 ^ 30) _ (by
    have : (0 : ℝ) < ((40320 * Dn ^ 8 + 40320 * Y * Dn ^ 7 + 20160 * Y ^ 2 * Dn ^ 6 + 6720 * Y ^ 3 * Dn ^ 5 + 1680 * Y ^ 4 * Dn ^ 4 +
      336 * Y ^ 5 * Dn ^ 3 + 56 * Y ^ 6 * Dn ^ 2 + 8 * Y ^ 7 * Dn + Y ^ 8 : ℤ) : ℝ) := by rw [hden]; positivity
    exact_mod_cast this)
  rw [hden] at hc
  have e1 : ((40320 * Dn ^ 8 * 2 ^ 30 : ℤ) : ℝ) / (40320 * (Dn : ℝ) ^ 8 * T8) = 2 ^ 30 / T8 := by
    push_cast; field_simp; norm_num
  rw [e1] at hc
  unfold X.termInt
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  calc (Real.exp y)⁻¹ * 2 ^ 30 ≤ T8⁻¹ * 2 ^ 30 := by gcongr
    _ = 2 ^ 30 / T8 := by ring
    _ ≤ _ := hc

theorem filter_map_sum {α : Type*} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map fun k => if p k then g k else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem others_sum (i : Fin T) (g : Fin T → ℝ) :
    ((X.others i).map g).sum = ∑ k, if (k.val + 1 < i.val || k = i) then g k else 0 := by
  rw [X.others, filter_map_sum, Fin.sum_univ_def]

/-- The real part of the leak bound: score bounds `L ≤ s_j`, `s_k ≤ U_k`, and `∑ exp(U_k − L) ≤ S` give attention on `j` of at least `1/(1+S)`. -/
theorem attn_lb (θ : X.L1W K T d) (c : Fin T → Fin K) (i j : Fin T) (hij : j.val + 1 = i.val) (L : ℝ) (U : Fin T → ℝ)
    (hL : L ≤ θ.score (c i) i (c j) j) (hU : ∀ k ∈ X.others i, θ.score (c i) i (c k) k ≤ U k) (S : ℝ)
    (hS : ((X.others i).map fun k => Real.exp (U k - L)).sum ≤ S) : 1 / (1 + S) ≤ θ.attn c i j := by
  set e : Fin T → ℝ := fun k => Real.exp (θ.score (c i) i (c k) k)
  have hji : j ≤ i := by rw [Fin.le_def]; omega
  have hden : ∑ j' ∈ Finset.univ.filter (· ≤ i), e j' = e j + ((X.others i).map e).sum := by
    rw [others_sum, Finset.sum_filter]
    rw [show e j = ∑ k, if k = j then e k else 0 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = j
    · subst h1; simp [hji, Fin.ext_iff]; omega
    · by_cases h2 : k ≤ i
      · have : k.val + 1 < i.val ∨ k = i := by
          rw [Fin.le_def] at h2; rcases Nat.lt_or_ge (k.val + 1) i.val with h | h
          · exact Or.inl h
          · right; ext; have : k.val ≠ j.val := fun h' => h1 (Fin.ext h'); omega
        simp [h1, h2, this]
      · have : ¬ (k.val + 1 < i.val ∨ k = i) := by
          rw [Fin.le_def] at h2; rintro (h | h)
          · omega
          · exact h2 (h ▸ le_refl _)
        simp [h1, h2, this]
  have ej : 0 < e j := Real.exp_pos _
  have hR : ((X.others i).map e).sum ≤ S * e j := by
    have step : ((X.others i).map e).sum ≤ ((X.others i).map fun k => Real.exp (U k - L) * e j).sum := by
      rw [others_sum, others_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · have hk' : k ∈ X.others i := by simp [X.others, hk]
        calc e k ≤ Real.exp (U k) := Real.exp_le_exp.mpr (hU k hk')
          _ = Real.exp (U k - L) * Real.exp L := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (U k - L) * e j := by gcongr; exact Real.exp_le_exp.mpr hL
      · rfl
    have : ((X.others i).map fun k => Real.exp (U k - L) * e j).sum = ((X.others i).map fun k => Real.exp (U k - L)).sum * e j := by
      rw [List.sum_map_mul_right]
    rw [this] at step
    exact step.trans (mul_le_mul_of_nonneg_right hS ej.le)
  have hS0 : 0 ≤ S := le_trans (List.sum_nonneg (by simp; intro _ _; exact (Real.exp_pos _).le)) hS
  simp only [X.L1W.attn, hji, ite_true]
  rw [hden]
  change 1 / (1 + S) ≤ e j / (e j + ((X.others i).map e).sum)
  have hR0 : 0 ≤ ((X.others i).map e).sum := List.sum_nonneg (by simp; intro _ _; exact (Real.exp_pos _).le)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem attn_nonneg (θ : X.L1W K T d) (c : Fin T → Fin K) (i j : Fin T) : 0 ≤ θ.attn c i j := by
  unfold X.L1W.attn; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · rfl

theorem mem_others {i k : Fin T} : k ∈ X.others i ↔ (k.val + 1 < i.val ∨ k = i) := by
  simp [X.others]

theorem l1_leak_sound (D : X.L1Data K T d) (hsd : 0 < D.sd) (hd : ((D.sd : ℕ) : ℝ) ^ 2 = d) (hc : D.chkCols = true)
    (hvec : ∀ t k, D.chkVec t k = true) (hq : ∀ b i, D.chkQuery b i = true)
    (c : Fin T → Fin K) (i j : Fin T) (hij : j.val + 1 = i.val) :
    1 - (D.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ D.θ.attn c i j := by
  have hsdR : (0 : ℝ) < D.sd := by exact_mod_cast hsd
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := by rw [← hd]; positivity
    exact_mod_cast this
  have h := hq (c i) i
  simp only [X.L1Data.chkQuery, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨hUb, hA⟩ := h
  have hA' := hA (c j) j
  simp only [hij, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hA'
  obtain ⟨hLb, hcase⟩ := hA'
  set Dn : ℤ := 2 ^ D.prec * D.sd with hDn
  have hDn0 : 0 < Dn := by positivity
  have hDnR : (Dn : ℝ) = 2 ^ D.prec * D.sd := by rw [hDn]; push_cast; ring
  have hDnR0 : (0 : ℝ) < Dn := by exact_mod_cast hDn0
  rcases hcase with htriv | ⟨hUL, hlam⟩
  · have : (1 : ℝ) ≤ (D.lam (c j) (c i) i : ℝ) / 2 ^ 30 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by linarith [htriv] : (2 : ℤ) ^ 30 ≤ D.lam (c j) (c i) i).trans_eq' (by ring)
    linarith [attn_nonneg D.θ c i j]
  · set L : ℝ := (D.Lh (c j) (c i) i : ℝ) / Dn
    set U : Fin T → ℝ := fun k => (D.Uh (c i) i k : ℝ) / Dn
    set Sint : ℤ := ((X.others i).map fun k => X.termInt Dn (D.Lh (c j) (c i) i - D.Uh (c i) i k)).sum
    have hL : L ≤ D.θ.score (c i) i (c j) j := by
      have := (score_mem D hd0 hsd hd hc hvec (c i) i (c j) j).1
      rw [← hDnR] at this
      refine le_trans ?_ this
      exact div_le_div_of_nonneg_right (by exact_mod_cast hLb) hDnR0.le
    have hU : ∀ k ∈ X.others i, D.θ.score (c i) i (c k) k ≤ U k := by
      intro k hk
      have hb := hUb k hk
      have hs := (score_mem D hd0 hsd hd hc hvec (c i) i (c k) k).2
      rw [← hDnR] at hs
      refine hs.trans (div_le_div_of_nonneg_right ?_ hDnR0.le)
      by_cases hki : k = i
      · subst hki; simp only [ite_true, decide_eq_true_eq] at hb; exact_mod_cast hb
      · simp only [hki, ite_false, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hb
        exact_mod_cast hb (c k)
    have hS : ((X.others i).map fun k => Real.exp (U k - L)).sum ≤ (Sint : ℝ) / 2 ^ 30 := by
      have hterm : ∀ k ∈ X.others i, Real.exp (U k - L) ≤ (X.termInt Dn (D.Lh (c j) (c i) i - D.Uh (c i) i k) : ℝ) / 2 ^ 30 := by
        intro k hk
        have hY : 0 ≤ D.Lh (c j) (c i) i - D.Uh (c i) i k := by
          have := (List.all_eq_true.mp hUL) k hk; simp only [decide_eq_true_eq] at this; linarith
        have := termInt_sound Dn _ hDn0 hY
        convert this using 2; simp only [U, L]; push_cast; ring
      simp only [Sint]; push_cast
      rw [List.map_map, others_sum, others_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · exact hterm k (mem_others.mpr (by simpa using hk))
      · simp
    have hS0 : (0 : ℝ) ≤ Sint := by
      have : (0 : ℝ) ≤ ((X.others i).map fun k => Real.exp (U k - L)).sum := List.sum_nonneg (by simp; intro _ _; exact (Real.exp_pos _).le)
      have := this.trans hS; have h30 : (0 : ℝ) < 2 ^ 30 := by positivity
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h30))
    have key := attn_lb D.θ c i j hij L U hL hU _ hS
    refine le_trans ?_ key
    have hlamR : (2 : ℝ) ^ 30 * Sint ≤ (D.lam (c j) (c i) i : ℝ) * (2 ^ 30 + Sint) := by exact_mod_cast hlam
    rw [show (1 : ℝ) / (1 + (Sint : ℝ) / 2 ^ 30) = 2 ^ 30 / (2 ^ 30 + Sint) by field_simp]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    have hp : (0 : ℝ) < 2 ^ 30 + Sint := by positivity
    rw [show (1 : ℝ) - 2 ^ 30 / (2 ^ 30 + Sint) = Sint / (2 ^ 30 + Sint) by field_simp; ring]
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith

/-! ## A9 Tier 1′ generic theorems (context-dependent transfer and the norm-chain pieces) -/

theorem hellinger_transfer_avg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (pstar : ι → κ → ℝ)
    (u v : ι → κ → ℝ) (c0 ε : ι → ℝ) (hε : ∀ c, 0 ≤ ε c) (h : ∀ c y, |u c y - v c y - c0 c| ≤ ε c) :
    |Real.sqrt (X.hS pstar (fun c => softmax (u c))) - Real.sqrt (X.hS pstar (fun c => softmax (v c)))| ≤
      Real.sqrt ((∑ c, (Real.exp (ε c) - 1) ^ 2) / (2 * Fintype.card ι)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hBC : ‖sqv (fun c => softmax (u c)) - sqv (fun c => softmax (v c))‖ ^ 2 ≤ ∑ c, (Real.exp (ε c) - 1) ^ 2 := by
    rw [sqv_dist_sq]; exact sum_le_sum fun c _ => hell_ctx_le (hε c) (h c)
  have tri := abs_norm_sub_sub_le (sqv pstar) (sqv (fun c => softmax (u c))) (sqv (fun c => softmax (v c)))
  have h2 : ‖sqv (fun c => softmax (u c)) - sqv (fun c => softmax (v c))‖ ≤ Real.sqrt (∑ c, (Real.exp (ε c) - 1) ^ 2) := by
    simpa [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt hBC
  rw [sqrt_hS, sqrt_hS, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_div' _ (by positivity)]
  gcongr
  exact tri.trans h2

theorem softmax_l1_osc {κ : Type*} [Fintype κ] [Nonempty κ] (s t : κ → ℝ) {lo hi : ℝ} (h : ∀ k, lo ≤ t k - s k ∧ t k - s k ≤ hi) :
    ∑ k, |softmax t k - softmax s k| ≤ Real.exp (hi - lo) - 1 := by
  set S := ∑ j, Real.exp (s j) with hS
  set W := ∑ j, Real.exp (s j) * Real.exp (t j - s j) with hW
  have hS0 : 0 < S := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have hWlo : Real.exp lo * S ≤ W := by
    rw [hS, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; gcongr; exact (h j).1
  have hWhi : W ≤ Real.exp hi * S := by
    rw [hS, mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm (Real.exp hi)]; gcongr; exact (h j).2
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hWlo
  have hlh : lo ≤ hi := (h (Classical.arbitrary κ)).1.trans (h _).2
  have ht : ∀ k, softmax t k = Real.exp (s k) * Real.exp (t k - s k) / W := by
    intro k; simp only [softmax, partition, ← Real.exp_add, add_sub_cancel, hW]
  have key : ∀ k, |softmax t k - softmax s k| ≤ softmax s k * (Real.exp (hi - lo) - 1) := by
    intro k
    have hq : softmax t k - softmax s k = softmax s k * (Real.exp (t k - s k) * S / W - 1) := by
      rw [ht k]; simp only [softmax, partition, ← hS]; field_simp
    rw [hq, abs_mul, abs_of_pos (softmax_pos s k)]
    refine mul_le_mul_of_nonneg_left ?_ (softmax_pos s k).le
    have q_hi : Real.exp (t k - s k) * S / W ≤ Real.exp (hi - lo) := by
      rw [div_le_iff₀ hW0]
      calc Real.exp (t k - s k) * S ≤ Real.exp hi * S := by gcongr; exact (h k).2
        _ = Real.exp (hi - lo) * (Real.exp lo * S) := by rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]
        _ ≤ Real.exp (hi - lo) * W := by gcongr
    have q_lo : Real.exp (lo - hi) ≤ Real.exp (t k - s k) * S / W := by
      rw [le_div_iff₀ hW0]
      calc Real.exp (lo - hi) * W ≤ Real.exp (lo - hi) * (Real.exp hi * S) := by gcongr
        _ = Real.exp lo * S := by rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]
        _ ≤ Real.exp (t k - s k) * S := by gcongr; exact (h k).1
    have e2 : 1 - Real.exp (lo - hi) ≤ Real.exp (hi - lo) - 1 := by
      have := Real.add_one_le_exp (hi - lo); have := Real.add_one_le_exp (lo - hi); linarith
    rw [abs_le]; constructor <;> linarith
  calc ∑ k, |softmax t k - softmax s k| ≤ ∑ k, softmax s k * (Real.exp (hi - lo) - 1) := sum_le_sum fun k _ => key k
    _ = Real.exp (hi - lo) - 1 := by rw [← sum_mul, sum_softmax, one_mul]

theorem nrm_sum_le {κ : Type*} [Fintype κ] {n : ℕ} (g : κ → Fin n → ℝ) :
    X.nrm (fun e => ∑ k, g k e) ≤ ∑ k, X.nrm (g k) := by
  rw [nrm_eq_norm]
  have : (WithLp.toLp 2 (fun e => ∑ k, g k e) : EuclideanSpace ℝ (Fin n)) = ∑ k, WithLp.toLp 2 (g k) := by
    ext e; simp
  rw [this]; refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun k _ => (nrm_eq_norm _).symm

theorem mix_dev {κ : Type*} [Fintype κ] {n : ℕ} (a b : κ → ℝ) (ha : ∑ k, a k = 1) (hb : ∑ k, b k = 1) (V : κ → Fin n → ℝ)
    (c : Fin n → ℝ) {R : ℝ} (hR : ∀ k, X.nrm (fun e => V k e - c e) ≤ R) :
    X.nrm (fun e => ∑ k, (a k - b k) * V k e) ≤ (∑ k, |a k - b k|) * R := by
  have h0 : ∀ e, ∑ k, (a k - b k) * V k e = ∑ k, (a k - b k) * (V k e - c e) := by
    intro e
    have : ∑ k, (a k - b k) * c e = 0 := by rw [← sum_mul, sum_sub_distrib, ha, hb, sub_self, zero_mul]
    simp only [mul_sub, sum_sub_distrib, this, sub_zero]
  simp only [h0]
  refine (nrm_sum_le _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun k _ => by rw [nrm_smul]; exact mul_le_mul_of_nonneg_left (hR k) (abs_nonneg _)

theorem logit_ln_perturb {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps) (x r γ β u : Fin n → ℝ) {ρ σ : ℝ}
    (hr : X.nrm r ≤ ρ) (hσ : σ ≤ X.sig eps x) (hgap : ρ / Real.sqrt n < σ) :
    |∑ e, (γ e * X.ln0 eps (fun j => x j + r j) e + β e) * u e - ∑ e, (γ e * X.ln0 eps x e + β e) * u e| ≤
      X.nrm (fun e => γ e * u e) * (2 * ρ / (σ - ρ / Real.sqrt n)) := by
  set D := fun e => X.ln0 eps (fun j => x j + r j) e - X.ln0 eps x e
  have hsum : ∑ e, (γ e * X.ln0 eps (fun j => x j + r j) e + β e) * u e - ∑ e, (γ e * X.ln0 eps x e + β e) * u e =
      ∑ e, (γ e * u e) * D e := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by simp only [D]; ring
  have cs : |∑ e, (γ e * u e) * D e| ≤ X.nrm (fun e => γ e * u e) * X.nrm D := by
    rw [← Real.sqrt_sq_eq_abs, X.nrm, X.nrm, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [hsum]
  exact cs.trans (mul_le_mul_of_nonneg_left (ln0_perturb hn heps x r hr hσ hgap) (nrm_nonneg _))

end FiveAxioms.ProvedX
