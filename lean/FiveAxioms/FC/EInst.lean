import FiveAxioms.FC.ESc

/-! FC6 E_s, generic part (merged module: lake 4.37 re-prints import warnings once per weighted import path, so a chain of
modules doubles the log at each step; state/DECISIONS.md "FC6 imports and lake logs"). Sections, in order: interval boxes (EBox),
attention/score/value enclosures (ENuS), the h-differences (EhD), the final assembly and soundness (EFin), the evaluator `Es`
and `Es_FC5` (EDef), and the generic instance adapters (EInst). -/

-- ================================================================ EBox

/-! # FC6: integer upper bounds on attention-weighted sums (vertex and LP bounds of FC-DEF-E)

Keys are a `Finset` `s`; integers are at scale `2^-P` (products at `2^-2P`).
* `vtxUp`: for positive weights `e_j` with `l_j ≤ e_j ≤ u_j`, `l_j ∈ [LL_j, LH_j]`, `u_j ∈ [UL_j, UH_j]`, an upper bound on
  `∑ e_j w_j / ∑ e_j`, the maximum over every threshold vertex (`ratio_le_vertex`) of an outward-rounded ratio.
* `lpUp`: for `a` in a box `[lo, hi]` with `∑ a = 1`, `λ + ∑ max(hi (w − λ), lo (w − λ))` for any integer `λ` (`lp_dual_le`). -/

open Finset

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable {ι : Type} [DecidableEq ι] {P : ℕ}

/-- ceiling of `n / d` (d > 0). -/
def cdivI (n d : ℤ) : ℤ := -((-n) / d)

theorem le_cdivI (n d : ℤ) (hd : 0 < d) : (n : ℝ) / d ≤ (cdivI n d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 := Int.ediv_mul_le (-n) (ne_of_gt hd)
  have h1 : ((((-n) / d : ℤ) : ℝ)) * (d : ℝ) ≤ -(n : ℝ) := by exact_mod_cast h0
  rw [div_le_iff₀ hd']; simp only [cdivI]; push_cast; linarith

/-- vertex condition of threshold `t`. -/
def vcond (w : ι → ℤ) (t : Option ℤ) (j : ι) : Bool := match t with
  | none => false
  | some τ => decide (τ ≤ w j)

def vlo (UL LL : ι → ℤ) (w : ι → ℤ) (t : Option ℤ) (j : ι) : ℤ := if vcond w t j then UL j else LL j
def vhi (UH LH : ι → ℤ) (w : ι → ℤ) (t : Option ℤ) (j : ι) : ℤ := if vcond w t j then UH j else LH j
/-- upper bound on `vtx_j w_j` (scale `2^-2P`). -/
def vnum (UL UH LL LH w : ι → ℤ) (t : Option ℤ) (j : ι) : ℤ := max (vlo UL LL w t j * w j) (vhi UH LH w t j * w j)

def ratioUp (s : Finset ι) (UL UH LL LH w : ι → ℤ) (t : Option ℤ) : ℤ :=
  let N := ∑ j ∈ s, vnum UL UH LL LH w t j
  if 0 ≤ N then cdivI N (∑ j ∈ s, vlo UL LL w t j) else cdivI N (∑ j ∈ s, vhi UH LH w t j)

def thr (s : Finset ι) (w : ι → ℤ) : Finset (Option ℤ) := insert none (s.image fun j => some (w j))

def vtxUp (s : Finset ι) (UL UH LL LH w : ι → ℤ) : ℤ := ((thr s w).image (ratioUp s UL UH LL LH w)).max' (by simp [thr])

def vtxOK (s : Finset ι) (UL LL w : ι → ℤ) : Bool := decide (∀ t ∈ thr s w, 0 < ∑ j ∈ s, vlo UL LL w t j)

/-- the real threshold of an integer threshold. -/
noncomputable def rth (P : ℕ) (t : Option ℤ) : Option ℝ := Option.map (fun τ : ℤ => (τ : ℝ) / 2 ^ P) t

omit [DecidableEq ι] in
theorem vtx_rth (l u : ι → ℝ) (w : ι → ℤ) (t : Option ℤ) (j : ι) :
    vtx l u (fun j => (w j : ℝ) / 2 ^ P) (rth P t) j = if vcond w t j then u j else l j := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  rcases t with _ | τ
  · simp [rth, vtx, vcond]
  · simp only [rth, Option.map, vtx, vcond]
    by_cases h : τ ≤ w j
    · have h' : (τ : ℝ) / 2 ^ P ≤ (w j : ℝ) / 2 ^ P := div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le
      simp [h, h']
    · have h' : ¬ (τ : ℝ) / 2 ^ P ≤ (w j : ℝ) / 2 ^ P := fun hh => h (by exact_mod_cast (div_le_div_iff_of_pos_right hp).1 hh)
      simp [h, h']

/-- real weights and their enclosures. -/
structure VBox (s : Finset ι) (P : ℕ) (e l u : ι → ℝ) (UL UH LL LH : ι → ℤ) : Prop where
  lpos : ∀ j ∈ s, 0 < l j
  le : ∀ j ∈ s, l j ≤ e j ∧ e j ≤ u j
  lm : ∀ j ∈ s, Iv.mem P (l j) ⟨LL j, LH j⟩
  um : ∀ j ∈ s, Iv.mem P (u j) ⟨UL j, UH j⟩

omit [DecidableEq ι] in
theorem ratio_thr (s : Finset ι) (e l u : ι → ℝ) (UL UH LL LH w : ι → ℤ) (hB : VBox s P e l u UL UH LL LH) (t : Option ℤ)
    (hD : 0 < ∑ j ∈ s, vlo UL LL w t j) :
    (∑ j ∈ s, vtx l u (fun j => (w j : ℝ) / 2 ^ P) (rth P t) j * ((w j : ℝ) / 2 ^ P)) /
      ∑ j ∈ s, vtx l u (fun j => (w j : ℝ) / 2 ^ P) (rth P t) j ≤ (ratioUp s UL UH LL LH w t : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set v := fun j => vtx l u (fun j => (w j : ℝ) / 2 ^ P) (rth P t) j
  -- each vertex weight lies in its integer enclosure
  have hv : ∀ j ∈ s, ((vlo UL LL w t j : ℤ) : ℝ) / 2 ^ P ≤ v j ∧ v j ≤ ((vhi UH LH w t j : ℤ) : ℝ) / 2 ^ P := by
    intro j hj
    simp only [v, vtx_rth, vlo, vhi]
    split_ifs
    · exact hB.um j hj
    · exact hB.lm j hj
  have hnum : ∑ j ∈ s, v j * ((w j : ℝ) / 2 ^ P) ≤ ((∑ j ∈ s, vnum UL UH LL LH w t j : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
    push_cast; rw [Finset.sum_div, Finset.sum_div]; refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2⟩ := hv j hj
    have L := lin_bd (v j) _ _ ((w j : ℝ) / 2 ^ P) h1 h2
    refine le_trans L.2 ?_
    simp only [vnum]; push_cast
    rw [div_div, ← max_div_div_right (by positivity)]
    apply max_le_max <;> (field_simp; rfl)
  have hden1 : ((∑ j ∈ s, vlo UL LL w t j : ℤ) : ℝ) / 2 ^ P ≤ ∑ j ∈ s, v j := by
    push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun j hj => (hv j hj).1
  have hden2 : ∑ j ∈ s, v j ≤ ((∑ j ∈ s, vhi UH LH w t j : ℤ) : ℝ) / 2 ^ P := by
    push_cast; rw [Finset.sum_div]; exact Finset.sum_le_sum fun j hj => (hv j hj).2
  set N := ∑ j ∈ s, vnum UL UH LL LH w t j
  set Dl := ∑ j ∈ s, vlo UL LL w t j
  set Dh := ∑ j ∈ s, vhi UH LH w t j
  have hDl : (0 : ℝ) < (Dl : ℝ) / 2 ^ P := div_pos (by exact_mod_cast hD) hp
  have hV : 0 < ∑ j ∈ s, v j := lt_of_lt_of_le hDl hden1
  have hDh : (0 : ℝ) < (Dh : ℝ) / 2 ^ P := lt_of_lt_of_le hV hden2
  have hDh' : 0 < Dh := by have := hDh; rw [div_pos_iff_of_pos_right hp] at this; exact_mod_cast this
  show (∑ j ∈ s, v j * ((w j : ℝ) / 2 ^ P)) / ∑ j ∈ s, v j ≤ _
  simp only [ratioUp]
  rw [div_le_iff₀ hV]
  split_ifs with hN
  · have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast hN
    have hD0 : (0 : ℝ) < Dl := by exact_mod_cast hD
    have hc := le_cdivI N Dl hD
    calc _ ≤ (N : ℝ) / 2 ^ P / 2 ^ P := hnum
      _ = ((N : ℝ) / Dl) / 2 ^ P * ((Dl : ℝ) / 2 ^ P) := by field_simp
      _ ≤ ((N : ℝ) / Dl) / 2 ^ P * ∑ j ∈ s, v j := mul_le_mul_of_nonneg_left hden1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hp.le) hV.le
  · have hNn : (N : ℝ) < 0 := by exact_mod_cast not_le.1 hN
    have hc := le_cdivI N Dh hDh'
    have hDh'' : (0 : ℝ) < Dh := by exact_mod_cast hDh'
    have hq : (N : ℝ) / Dh / 2 ^ P < 0 := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hNn hDh'') hp
    calc _ ≤ (N : ℝ) / 2 ^ P / 2 ^ P := hnum
      _ = ((N : ℝ) / Dh) / 2 ^ P * ((Dh : ℝ) / 2 ^ P) := by field_simp
      _ ≤ ((N : ℝ) / Dh) / 2 ^ P * ∑ j ∈ s, v j := mul_le_mul_of_nonpos_left hden2 hq.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hp.le) hV.le

/-- **vertex bound.** -/
theorem vtxUp_sound (s : Finset ι) (hne : s.Nonempty) (e l u : ι → ℝ) (UL UH LL LH w : ι → ℤ) (hB : VBox s P e l u UL UH LL LH)
    (hok : vtxOK s UL LL w = true) :
    (∑ j ∈ s, e j * ((w j : ℝ) / 2 ^ P)) / ∑ j ∈ s, e j ≤ (vtxUp s UL UH LL LH w : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨θ, hθ, h⟩ := ratio_le_vertex s hne e l u (fun j => (w j : ℝ) / 2 ^ P) hB.lpos hB.le
  simp only [vtxOK, decide_eq_true_eq] at hok
  -- lift the real threshold to an integer threshold
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ thr s w, θ = rth P t := by
    simp only [Finset.mem_insert, Finset.mem_image] at hθ
    rcases hθ with rfl | ⟨r, ⟨j, hj, rfl⟩, rfl⟩
    · exact ⟨none, by simp [thr], rfl⟩
    · exact ⟨some (w j), by simp only [thr, Finset.mem_insert, Finset.mem_image]; exact Or.inr ⟨j, hj, rfl⟩, rfl⟩
  refine le_trans h (le_trans (ratio_thr s e l u UL UH LL LH w hB t (hok t ht)) ?_)
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ ht)

/-- LP dual bound (any integer `λ`). -/
def lpUp (s : Finset ι) (w lo hi : ι → ℤ) (lam : ℤ) : ℤ :=
  lam + cdivI (∑ j ∈ s, max (hi j * (w j - lam)) (lo j * (w j - lam))) (2 ^ P)

omit [DecidableEq ι] in
theorem lpUp_sound (s : Finset ι) (a : ι → ℝ) (w lo hi : ι → ℤ) (lam : ℤ)
    (ha : ∀ j ∈ s, (lo j : ℝ) / 2 ^ P ≤ a j ∧ a j ≤ (hi j : ℝ) / 2 ^ P) (hs : ∑ j ∈ s, a j = 1) :
    ∑ j ∈ s, a j * ((w j : ℝ) / 2 ^ P) ≤ (lpUp (P := P) s w lo hi lam : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have h := lp_dual_le s a (fun j => (lo j : ℝ) / 2 ^ P) (fun j => (hi j : ℝ) / 2 ^ P) (fun j => (w j : ℝ) / 2 ^ P) ha hs
    ((lam : ℝ) / 2 ^ P)
  refine le_trans h ?_
  have hc := le_cdivI (∑ j ∈ s, max (hi j * (w j - lam)) (lo j * (w j - lam))) (2 ^ P) (by positivity)
  simp only [lpUp]; push_cast at hc ⊢
  rw [add_div]; refine add_le_add le_rfl ?_
  calc ∑ j ∈ s, max ((hi j : ℝ) / 2 ^ P * ((w j : ℝ) / 2 ^ P - (lam : ℝ) / 2 ^ P)) ((lo j : ℝ) / 2 ^ P * ((w j : ℝ) / 2 ^ P - (lam : ℝ) / 2 ^ P))
      = (∑ j ∈ s, max ((hi j : ℝ) * ((w j : ℝ) - lam)) ((lo j : ℝ) * ((w j : ℝ) - lam))) / 2 ^ P / 2 ^ P := by
        rw [Finset.sum_div, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_div, ← max_div_div_right (by positivity)]; congr 1 <;> field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hc hp.le

end FiveAxioms.FC.Ev

/-! # FC6: attention box of FC-DEF-E

From a score box `|s_{ij} − C − sp_j| ≤ rp_j` (integers at scale `2^-P`, any common shift `C`) the exponential weights
`e_j = exp(s_{ij} − C − mx)` lie in `[l_j, u_j]` with `l_j = exp(sp_j − rp_j − mx)`, `u_j = exp(sp_j + rp_j − mx)`; the integer
enclosures `Alo`, `Ahi` of `l`, `u` then give `lo_j ≤ csm s i j ≤ hi_j` (`box_upper`/`box_lower`). -/

open Finset

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable {P T : ℕ}

theorem csm_le_one (s : Fin T → Fin T → ℝ) (i j : Fin T) : csm s i j ≤ 1 := by
  rw [← csm_sum s i]
  exact Finset.single_le_sum (f := fun j => csm s i j) (fun k _ => csm_nonneg s i k) (Finset.mem_univ j)

/-- row maximum of `sp + rp` over the keys `j ≤ i`. -/
def mxR (sp rp : Fin T → ℤ) (i : Fin T) : ℤ := ((Finset.univ.filter (· ≤ i)).image fun j => sp j + rp j).max' (by
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, le_refl i⟩)⟩)

def ptI (z : ℤ) : Iv := ⟨z, z⟩

def AloI (P : ℕ) (sp rp : Fin T → ℤ) (i : Fin T) (j : Fin T) : Iv :=
  if j ≤ i then expI P (ptI (sp j - rp j - mxR sp rp i)) else ⟨0, 0⟩
def AhiI (P : ℕ) (sp rp : Fin T → ℤ) (i : Fin T) (j : Fin T) : Iv :=
  if j ≤ i then expI P (ptI (sp j + rp j - mxR sp rp i)) else ⟨0, 0⟩

/-- attention box (memoised enclosures `Al`, `Ah` of the weights; `Sl`, `Sh` their sums). -/
def hiA (P : ℕ) (Al Ah : Fin T → Iv) (Sl : Iv) (j : Fin T) : ℤ :=
  let den := Iv.sub ((Ah j).add Sl) (Al j)
  if 0 < den.lo then min (divI P (Ah j) den).hi (2 ^ P) else 2 ^ P
def loA (P : ℕ) (Al Ah : Fin T → Iv) (Sh : Iv) (j : Fin T) : ℤ :=
  let den := Iv.sub ((Al j).add Sh) (Ah j)
  if 0 < den.lo then max (divI P (Al j) den).lo 0 else 0

theorem mem_ptI (z : ℤ) : Iv.mem P ((z : ℝ) / 2 ^ P) (ptI z) := ⟨le_rfl, le_rfl⟩

theorem sum_mask (f : Fin T → ℝ) (i : Fin T) : ∑ j, (if j ≤ i then f j else 0) = ∑ j ∈ Finset.univ.filter (· ≤ i), f j :=
  (Finset.sum_filter _ _).symm

/-- **attention box.** -/
theorem attn_box (s : Fin T → Fin T → ℝ) (C : ℝ) (sp rp : Fin T → ℤ) (i : Fin T)
    (hs : ∀ j, j ≤ i → |s i j - C - (sp j : ℝ) / 2 ^ P| ≤ (rp j : ℝ) / 2 ^ P) (j : Fin T) (hj : j ≤ i) :
    ((loA P (AloI P sp rp i) (AhiI P sp rp i) (sumI (AhiI P sp rp i)) j : ℤ) : ℝ) / 2 ^ P ≤ csm s i j ∧
      csm s i j ≤ ((hiA P (AloI P sp rp i) (AhiI P sp rp i) (sumI (AloI P sp rp i)) j : ℤ) : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set M := mxR sp rp i
  set S := Finset.univ.filter (· ≤ i)
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  set e : Fin T → ℝ := fun k => Real.exp (s i k - (C + (M : ℝ) / 2 ^ P))
  set l : Fin T → ℝ := fun k => Real.exp (((sp k - rp k - M : ℤ) : ℝ) / 2 ^ P)
  set u : Fin T → ℝ := fun k => Real.exp (((sp k + rp k - M : ℤ) : ℝ) / 2 ^ P)
  have hl : ∀ k ∈ S, 0 < l k := fun k _ => Real.exp_pos _
  have he : ∀ k ∈ S, l k ≤ e k ∧ e k ≤ u k := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have h := abs_le.1 (hs k hk')
    constructor <;> refine Real.exp_le_exp.2 ?_ <;> push_cast <;> simp only [sub_div, add_div] <;> linarith
  have hcsm : csm s i j = e j / ∑ k ∈ S, e k := by
    rw [csm_shift s i j (C + (M : ℝ) / 2 ^ P), sum_mask]; simp only [hj, ↓reduceIte, e]; rfl
  -- membership of the weights
  have mAl : ∀ k, Iv.mem P (if k ≤ i then l k else 0) (AloI P sp rp i k) := fun k => by
    simp only [AloI]; split_ifs
    · exact mem_expI (mem_ptI _)
    · simp [Iv.mem]
  have mAh : ∀ k, Iv.mem P (if k ≤ i then u k else 0) (AhiI P sp rp i k) := fun k => by
    simp only [AhiI]; split_ifs
    · exact mem_expI (mem_ptI _)
    · simp [Iv.mem]
  have mSl := mem_sumI _ _ mAl
  have mSh := mem_sumI _ _ mAh
  rw [sum_mask] at mSl mSh
  have mAlj : Iv.mem P (l j) (AloI P sp rp i j) := by have := mAl j; simpa only [hj, ↓reduceIte] using this
  have mAhj : Iv.mem P (u j) (AhiI P sp rp i j) := by have := mAh j; simpa only [hj, ↓reduceIte] using this
  have hrest : ∀ f : Fin T → ℝ, ∑ k ∈ S.erase j, f k = ∑ k ∈ S, f k - f j := fun f => by
    rw [← Finset.sum_erase_add _ _ hjS]; ring
  rw [hcsm]
  constructor
  · simp only [loA]
    split_ifs with hd
    · refine le_trans ?_ (box_lower S e l u hl he j hjS)
      rw [hrest]
      have hm := mem_divI mAlj (iv_mem_sub (iv_mem_add mAlj mSh) mAhj) hd
      push_cast
      rw [← max_div_div_right hp.le]
      refine max_le (by rw [show l j + (∑ k ∈ S, u k - u j) = l j + ∑ k ∈ S, u k - u j by ring]; exact hm.1) ?_
      rw [zero_div]
      have : 0 ≤ ∑ k ∈ S, u k - u j := by rw [← hrest]; exact Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
      exact div_nonneg (Real.exp_pos _).le (by have := Real.exp_pos (((sp j - rp j - M : ℤ) : ℝ) / 2 ^ P); simp only [l]; linarith)
    · rw [Int.cast_zero, zero_div]
      exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
  · have h1 : e j / ∑ k ∈ S, e k ≤ 1 := by rw [← hcsm]; exact csm_le_one s i j
    have h2p : ((2 ^ P : ℤ) : ℝ) / 2 ^ P = 1 := by push_cast; exact div_self hp.ne'
    simp only [hiA]
    split_ifs with hd
    · have hA : e j / ∑ k ∈ S, e k ≤ ((divI P (AhiI P sp rp i j) (Iv.sub ((AhiI P sp rp i j).add (sumI (AloI P sp rp i))) (AloI P sp rp i j))).hi : ℝ) / 2 ^ P := by
        refine le_trans (box_upper S e l u hl he j hjS) ?_
        rw [hrest]
        have hm := mem_divI mAhj (iv_mem_sub (iv_mem_add mAhj mSl) mAlj) hd
        rw [show u j + (∑ k ∈ S, l k - l j) = u j + ∑ k ∈ S, l k - l j by ring]; exact hm.2
      push_cast; rw [← min_div_div_right hp.le]
      exact le_min hA (by have := h2p; push_cast at this; rw [this]; exact h1)
    · rw [h2p]; exact h1

/-- **vertex bound for the attention row.** -/
theorem attn_vtx (s : Fin T → Fin T → ℝ) (C : ℝ) (sp rp : Fin T → ℤ) (i : Fin T)
    (hs : ∀ j, j ≤ i → |s i j - C - (sp j : ℝ) / 2 ^ P| ≤ (rp j : ℝ) / 2 ^ P) (w : Fin T → ℤ)
    (hok : vtxOK (Finset.univ.filter (· ≤ i)) (fun j => (AhiI P sp rp i j).lo) (fun j => (AloI P sp rp i j).lo) w = true) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), csm s i j * ((w j : ℝ) / 2 ^ P) ≤
      (vtxUp (Finset.univ.filter (· ≤ i)) (fun j => (AhiI P sp rp i j).lo) (fun j => (AhiI P sp rp i j).hi)
        (fun j => (AloI P sp rp i j).lo) (fun j => (AloI P sp rp i j).hi) w : ℝ) / 2 ^ P := by
  set M := mxR sp rp i
  set S := Finset.univ.filter (· ≤ i)
  set e : Fin T → ℝ := fun k => Real.exp (s i k - (C + (M : ℝ) / 2 ^ P))
  set l : Fin T → ℝ := fun k => Real.exp (((sp k - rp k - M : ℤ) : ℝ) / 2 ^ P)
  set u : Fin T → ℝ := fun k => Real.exp (((sp k + rp k - M : ℤ) : ℝ) / 2 ^ P)
  have hne : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl i⟩⟩
  have hB : VBox S P e l u (fun j => (AhiI P sp rp i j).lo) (fun j => (AhiI P sp rp i j).hi)
      (fun j => (AloI P sp rp i j).lo) (fun j => (AloI P sp rp i j).hi) := by
    refine ⟨fun k _ => Real.exp_pos _, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have h := abs_le.1 (hs k (Finset.mem_filter.1 hk).2)
      constructor <;> refine Real.exp_le_exp.2 ?_ <;> push_cast <;> simp only [sub_div, add_div] <;> linarith
    · have hk' := (Finset.mem_filter.1 hk).2
      have := mem_expI (P := P) (mem_ptI (P := P) (sp k - rp k - M))
      simp only [AloI, hk', ↓reduceIte]; exact this
    · have hk' := (Finset.mem_filter.1 hk).2
      have := mem_expI (P := P) (mem_ptI (P := P) (sp k + rp k - M))
      simp only [AhiI, hk', ↓reduceIte]; exact this
  have h := vtxUp_sound S hne e l u _ _ _ _ w hB hok
  refine le_trans (le_of_eq ?_) h
  have hpos : 0 < ∑ k ∈ S, e k := Finset.sum_pos (fun k _ => Real.exp_pos _) hne
  rw [eq_div_iff hpos.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.1 hj).2
  rw [csm_shift s i j (C + (M : ℝ) / 2 ^ P), sum_mask]
  simp only [hj', ↓reduceIte]
  change (e j / ∑ k ∈ S, e k) * ((w j : ℝ) / 2 ^ P) * (∑ k ∈ S, e k) = e j * ((w j : ℝ) / 2 ^ P)
  field_simp

end FiveAxioms.FC.Ev

/-! # FC6: frame projections of the layer-1 residuals (`h1proj`, `nh` of FC-DEF-E)

For a column family `col : Fin 64 → Fin m → ℚ` with tables `H x j r ∋ cent(e0(x, j)) · col_r` and `Vt x k r ∋ cent(v1(x, k)) · col_r`,
`h1proj j r = H(c_j, j) r + ∑_k a1_{jk} Vt(c_k, k) r ∋ cent(h1_j) · col_r` and `nh j r = h1proj j r · (1/σ_j) ∋ ln0(h1_j) · col_r`. -/

open Finset

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

variable {P : ℕ} {m : ℕ}

/-- `x · col_r`. -/
noncomputable def cdot (x : Fin 64 → ℝ) (col : Fin 64 → Fin m → ℚ) (r : Fin m) : ℝ := ∑ e, x e * (col e r : ℝ)

def h1projI (P : ℕ) (F : Fwd 63 64) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) (c : Fin 63 → Fin 8) (j : Fin 63) (r : Fin m) : Iv :=
  (H (c j) j r).add (dotI P (fun k => F.a1 j k) (fun k => Vt (c k) k r))

def invI (P : ℕ) (F : Fwd 63 64) (j : Fin 63) : Iv := divI P (ptI (2 ^ P)) (F.l2 j).sg

def nhI (P : ℕ) (F : Fwd 63 64) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) (c : Fin 63 → Fin 8) (j : Fin 63) (r : Fin m) : Iv :=
  Iv.mul P (h1projI P F H Vt c j r) (invI P F j)

/-- table enclosures for one column family. -/
structure ColTabs (P : ℕ) (θ : L3W 8 63 64) (col : Fin 64 → Fin m → ℚ) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) : Prop where
  h : ∀ x j r, Iv.mem P (cdot (cent (θ.toL2W.e0 x j)) col r) (H x j r)
  v : ∀ x k r, Iv.mem P (cdot (cent (θ.toL2W.v1 x k)) col r) (Vt x k r)

theorem cdot_add (x y : Fin 64 → ℝ) (col : Fin 64 → Fin m → ℚ) (r : Fin m) :
    cdot (fun e => x e + y e) col r = cdot x col r + cdot y col r := by
  simp only [cdot, add_mul, Finset.sum_add_distrib]

theorem cdot_sum (a : Fin 63 → ℝ) (v : Fin 63 → Fin 64 → ℝ) (col : Fin 64 → Fin m → ℚ) (r : Fin m) :
    cdot (fun e => ∑ k, a k * v k e) col r = ∑ k, a k * cdot (v k) col r := by
  simp only [cdot, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring

theorem cent_h1 (θ : L3W 8 63 64) (c : Fin 63 → Fin 8) (j : Fin 63) :
    cent (θ.toL2W.h1 c j) = fun e => cent (θ.toL2W.e0 (c j) j) e + ∑ k, θ.toL1W.attn c j k * cent (θ.toL2W.v1 (c k) k) e := by
  funext e
  have : θ.toL2W.h1 c j = fun e => θ.toL2W.e0 (c j) j e + (fun e => ∑ k, θ.toL1W.attn c j k * θ.toL2W.v1 (c k) k e) e := rfl
  rw [this, cent_add, cent_sum]

section
variable (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
include hsq hA hF

theorem mem_h1proj (col : Fin 64 → Fin m → ℚ) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) (hT : ColTabs P θ col H Vt)
    (j : Fin 63) (r : Fin m) :
    Iv.mem P (cdot (cent (θ.toL2W.h1 c j)) col r) (h1projI P (fwd P θ (mkAtoms P θ V sqd) sqd c) H Vt c j r) := by
  rw [cent_h1, cdot_add, cdot_sum]
  exact iv_mem_add (hT.h _ _ _) (mem_dotI _ _ _ _ (mem_a1 θ V sqd c hsq hA hF j) fun k => hT.v _ _ _)

theorem mem_inv (j : Fin 63) :
    Iv.mem P (1 / sig lnEps (θ.toL2W.h1 c j)) (invI P (fwd P θ (mkAtoms P θ V sqd) sqd c) j) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : Iv.mem P 1 (ptI (2 ^ P)) := by
    have := mem_ptI (P := P) (2 ^ P); push_cast at this; rwa [div_self hp.ne'] at this
  exact mem_divI h1 (mem_s2 θ V sqd c hsq hA hF j) ((fwdOK_parts θ V sqd c hsq hA hF).2.1 j)

theorem mem_nh (col : Fin 64 → Fin m → ℚ) (H Vt : Fin 8 → Fin 63 → Fin m → Iv) (hT : ColTabs P θ col H Vt)
    (j : Fin 63) (r : Fin m) :
    Iv.mem P (cdot (nJ θ c j) col r) (nhI P (fwd P θ (mkAtoms P θ V sqd) sqd c) H Vt c j r) := by
  have := iv_mem_mul (mem_h1proj θ V sqd c hsq hA hF col H Vt hT j r) (mem_inv θ V sqd c hsq hA hF j)
  convert this using 1
  · simp only [cdot, nJ, ln0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rfl

end

end FiveAxioms.FC.Ev

/-! # FC6: the per-position E-part of FC-DEF-E (definitions)

Integers at scale `2^-P`. `S i = {j | j ≤ i}` (the unmasked keys). All quantities are those of `fiveax/fc/e_lean.py::E_ctx`. -/

open Finset

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- frames, Gram constants and tables of FC-DEF-E. -/
structure EIn where
  al : Fin 64 → Fin 16 → ℚ
  be : Fin 64 → Fin 16 → ℚ
  sA : Fin 16 → ℚ
  pV : Fin 64 → Fin 16 → ℚ
  sV : Fin 16 → ℚ
  qV : Fin 64 → Fin 16 → ℚ
  qy : Fin 64 → Fin 16 → ℚ
  Fq : Fin 64 → Fin 16 → ℚ
  cq : Fin 16 → ℚ
  Fr : Fin 64 → Fin 8 → ℚ
  cr : Fin 8 → ℚ
  UQ : Fin 64 → Fin 16 → ℚ
  q1 : Fin 64 → Fin 16 → ℚ
  c1 : Fin 64 → ℚ
  cA : ℚ
  cQ1 : ℚ
  c117 : ℚ
  cQV : ℚ
  cV : ℚ
  hal : Fin 8 → Fin 63 → Fin 16 → Iv
  val : Fin 8 → Fin 63 → Fin 16 → Iv
  hbe : Fin 8 → Fin 63 → Fin 16 → Iv
  vbe : Fin 8 → Fin 63 → Fin 16 → Iv
  hpV : Fin 8 → Fin 63 → Fin 16 → Iv
  vpV : Fin 8 → Fin 63 → Fin 16 → Iv
  hqy : Fin 8 → Fin 63 → Fin 16 → Iv
  vqy : Fin 8 → Fin 63 → Fin 16 → Iv
  hFq : Fin 8 → Fin 63 → Fin 16 → Iv
  vFq : Fin 8 → Fin 63 → Fin 16 → Iv
  hFr : Fin 8 → Fin 63 → Fin 8 → Iv
  vFr : Fin 8 → Fin 63 → Fin 8 → Iv
  psi : Fin 8 → Fin 63 → Fin 16 → Iv
  nv1 : Fin 8 → Fin 63 → ℤ
  nRa : Fin 8 → Fin 8 → Fin 63 → Fin 16 → Iv
  nPR : Fin 8 → Fin 8 → Fin 63 → ℤ
  sR : Fin 8 → Fin 8 → Fin 63 → Iv
  nEt : Fin 8 → Fin 8 → Fin 63 → ℤ

def kS (i : Fin 63) : Finset (Fin 63) := Finset.univ.filter (· ≤ i)

/-- per-context data shared by all positions. -/
structure ECtx where
  nal : Fin 63 → Fin 16 → Iv
  nbe : Fin 63 → Fin 16 → Iv
  phi : Fin 63 → Fin 16 → Iv
  nFq : Fin 63 → Fin 16 → Iv
  vh : Fin 63 → Fin 8 → Iv
  qyp : Fin 63 → Fin 16 → Iv
  nnj : Fin 63 → Iv

def onePt (P : ℕ) : Iv := ptI (2 ^ P)
def natPt (P n : ℕ) : Iv := ptI (n * 2 ^ P)

/-- `‖ln0(x)‖ = 8 √(σ² − ε) / σ`. -/
def nnI (P : ℕ) (sg : Iv) : Iv := mulQ (divI P (sqrtI P (Iv.sub (sqI P sg) (epsI P))) sg) 8

def mkCtx (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) : ECtx :=
  let nal := memo2 (nhI P F D.hal D.val c)
  let nbe := memo2 (nhI P F D.hbe D.vbe c)
  let npV := memo2 (nhI P F D.hpV D.vpV c)
  let nFq := memo2 (nhI P F D.hFq D.vFq c)
  let nFr := memo2 (nhI P F D.hFr D.vFr c)
  ⟨nal, nbe, memo2 fun j r => mulQ (npV j r) (D.sV r), nFq, memo2 fun j t => (nFr j t).add (ofQ P (D.cr t)),
    memo2 (h1projI P F D.hqy D.vqy c), memo1 fun j => nnI P (F.l2 j).sg⟩

/-! ### the layer-1 gap `ν ≥ ‖Δn‖` -/

def offI (F : Fwd 63 64) (i k : Fin 63) : Iv := if k = prv i then ⟨0, 0⟩ else F.a1 i k

def lcI (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) (i : Fin 63) (r : Fin 16) : Iv :=
  Iv.sub (dotI P (offI F i) (fun k => D.psi (c k) k r)) (Iv.mul P (sumI (offI F i)) (D.psi (c (prv i)) (prv i) r))

def B1I (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) (i : Fin 63) : Iv :=
  (mulQ (sqrtI P (sumI fun r => sqI P (lcI P D F c i r))) D.cQ1).add (mulQ (sumI (offI F i)) (16 * D.c117))

def B2I (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) (i : Fin 63) : Iv :=
  (dotI P (offI F i) (fun k => ptI (D.nv1 (c k) k))).add (Iv.mul P (sumI (offI F i)) (ptI (D.nv1 (c (prv i)) (prv i))))

def nuI (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) (i : Fin 63) : Iv :=
  let G := (minI (B1I P D F c i) (B2I P D F c i)).hi
  let a := c (prv i); let b := c i
  minI ((divI P (ptI G) (F.l2 i).sg).add
      (Iv.mul P (ptI (D.nPR a b i)) (absI (Iv.sub (invI P F i) (divI P (onePt P) (D.sR a b i)))))) (natPt P 16)

/-! ### score box -/

def ctrI (P : ℕ) (D : EIn) (C : ECtx) (c : Fin 63 → Fin 8) (i j : Fin 63) : Iv :=
  dotI P (fun r => mulQ (Iv.sub (C.nal i r) (D.nRa (c (prv i)) (c i) i r)) (D.sA r)) (C.nbe j)

def rvI (P : ℕ) (D : EIn) (F : Fwd 63 64) (c : Fin 63 → Fin 8) (i : Fin 63) : ℤ :=
  ((mulQ (ptI (nuI P D F c i).hi) D.cA).add (ptI (D.nEt (c (prv i)) (c i) i))).hi

def scI (P : ℕ) (D : EIn) (F : Fwd 63 64) (C : ECtx) (c : Fin 63 → Fin 8) (i j : Fin 63) : Iv :=
  (F.sm i j).add (ctrI P D C c i j)

def spI (sc : Iv) : ℤ := (sc.lo + sc.hi) / 2

def rpI (P : ℕ) (rv : ℤ) (nn : Iv) (sc : Iv) : ℤ := (Iv.mul P (ptI rv) nn).hi + max (sc.hi - spI sc) (spI sc - sc.lo)

/-! ### the E-part at one position -/

/-- LP bound with the best breakpoint among the keys. -/
def lpB (P : ℕ) (S : Finset (Fin 63)) (hS : S.Nonempty) (w lo hi : Fin 63 → ℤ) : ℤ :=
  (S.image fun k => lpUp (P := P) S w lo hi (w k)).min' (hS.image _)

theorem kS_ne (i : Fin 63) : (kS i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl i⟩⟩

/-- all per-position intermediate quantities. -/
structure PQ where
  sp : Fin 63 → ℤ
  rp : Fin 63 → ℤ
  Al : Fin 63 → Iv
  Ah : Fin 63 → Iv
  hi_ : Fin 63 → ℤ
  lo_ : Fin 63 → ℤ
  pu : Fin 63 → ℤ
  pd : Fin 63 → ℤ
  dev : Fin 63 → ℤ
  dphi : Fin 63 → Fin 16 → Iv
  nvh : Fin 63 → ℤ
  nPD : ℤ
  sxl : Iv
  gj : Fin 63 → Iv
  gerr : ℤ
  base : Iv
  Lab : ℤ
  ssum : Iv
  rho2 : Iv
  sy64 : Iv

def mkPQ (P : ℕ) (D : EIn) (F : Fwd 63 64) (C : ECtx) (c : Fin 63 → Fin 8) (i : Fin 63) : PQ :=
  let S := kS i
  let rv := rvI P D F c i
  let sc := memo1 fun j => scI P D F C c i j
  let sp := fun j => spI (sc j)
  let rp := fun j => rpI P rv (C.nnj j) (sc j)
  let Al := memo1 (AloI P sp rp i)
  let Ah := memo1 (AhiI P sp rp i)
  let hi_ := fun j => hiA P Al Ah (sumI Al) j
  let lo_ := fun j => loA P Al Ah (sumI Ah) j
  let am := F.am i
  let pu := fun j => max (hi_ j - (am j).lo) 0
  let pd := fun j => max ((am j).hi - lo_ j) 0
  let tv := min (2 ^ P) (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j))
  let phibar := memo1 fun r => dotI P am (fun j => C.phi j r)
  let dphi := memo2 fun j r => Iv.sub (C.phi j r) (phibar r)
  let nvh := memo1 fun j => ((mulQ (sqrtI P (sumI fun r => sqI P (dphi j r))) D.cQV).add (ofQ P (8 * D.cV))).hi
  let mv := (S.image nvh).max' ((kS_ne i).image _)
  let nPD := min (cdivI (∑ j ∈ S, pu j * nvh j) (2 ^ P)) (cdivI (tv * mv) (2 ^ P)) +
    min (cdivI (∑ j ∈ S, pd j * nvh j) (2 ^ P)) (cdivI (tv * mv) (2 ^ P))
  let sy := (F.ly i).sg
  let ds := mulQ (ptI nPD) (1 / 8)
  let sxl := Iv.sub sy ds
  let Y := memo1 fun r => (C.qyp i r).add (dotI P am (fun j => (C.nFq j r).add (ofQ P (D.cq r))))
  let gj := memo1 fun j => dotI P Y (dphi j)
  let gerr := (mulQ (sqrtI P (Iv.mul P (Iv.sub (sqI P sy) (epsI P)) (natPt P 64))) (8 * D.cV)).hi
  let base := dotI P am gj
  let dev := fun j => max (pu j) (pd j)
  let dg := cdivI (∑ j ∈ S, dev j * gerr) (2 ^ P)
  let UL := fun j => (Ah j).lo
  let UH := fun j => (Ah j).hi
  let LL := fun j => (Al j).lo
  let LH := fun j => (Al j).hi
  let vu := vtxUp S UL UH LL LH (fun j => (gj j).hi)
  let vd := vtxUp S UL UH LL LH (fun j => -(gj j).lo)
  let Lab := max (vu - base.lo + dg) (vd + base.hi + dg)
  let ssum := sy.add sxl
  let rho2 := (Iv.mul P (divI P (Iv.mul P (ptI Lab) ds) (Iv.mul P (Iv.mul P sy ssum) (natPt P 64))) (natPt P 2)).add
    (divI P (Iv.mul P (ptI nPD) (ptI nPD)) (Iv.mul P ssum (natPt P 64)))
  ⟨sp, rp, Al, Ah, hi_, lo_, pu, pd, dev, dphi, nvh, nPD, sxl, gj, gerr, base, Lab, ssum, rho2, Iv.mul P sy (natPt P 64)⟩

/-- the readout-weighted values `wv_j` for class `t`. -/
def wvI (P : ℕ) (θ : L3W 8 63 64) (F : Fwd 63 64) (C : ECtx) (Q : PQ) (i : Fin 63) (t : Fin 8) (j : Fin 63) : Iv :=
  Iv.sub (C.vh j t) (Iv.mul P (mI θ F i t) (divI P (Q.gj j) Q.sy64))

def werrI (P : ℕ) (θ : L3W 8 63 64) (F : Fwd 63 64) (Q : PQ) (i : Fin 63) (t : Fin 8) : ℤ :=
  cdivI ((absI (divI P (mI θ F i t) Q.sy64)).hi * Q.gerr) (2 ^ P)

def UtI (P : ℕ) (θ : L3W 8 63 64) (F : Fwd 63 64) (C : ECtx) (Q : PQ) (i : Fin 63) (t : Fin 8) : ℤ :=
  let S := kS i
  let wv := memo1 (wvI P θ F C Q i t)
  let basew := dotI P (F.am i) wv
  let UL := fun j => (Q.Ah j).lo
  let UH := fun j => (Q.Ah j).hi
  let LL := fun j => (Q.Al j).lo
  let LH := fun j => (Q.Al j).hi
  let upv := min (lpB P S (kS_ne i) (fun j => (wv j).hi) Q.lo_ Q.hi_) (vtxUp S UL UH LL LH (fun j => (wv j).hi))
  let dnv := min (lpB P S (kS_ne i) (fun j => -(wv j).lo) Q.lo_ Q.hi_) (vtxUp S UL UH LL LH (fun j => -(wv j).lo))
  let de := cdivI (∑ j ∈ S, Q.dev j * werrI P θ F Q i t) (2 ^ P)
  max (upv - basew.lo + de) (dnv + basew.hi + de)

def GtI (P : ℕ) (θ : L3W 8 63 64) (F : Fwd 63 64) (C : ECtx) (Q : PQ) (i : Fin 63) (t : Fin 8) : ℤ :=
  (divI P ((ptI (UtI P θ F C Q i t)).add (Iv.mul P (absI (mI θ F i t)) Q.rho2)) Q.sxl).hi

/-- positivity / vertex flags of one position. -/
def posOK (P : ℕ) (θ : L3W 8 63 64) (D : EIn) (F : Fwd 63 64) (C : ECtx) (Q : PQ) (c : Fin 63 → Fin 8) (i : Fin 63) : Bool :=
  let S := kS i
  let UL := fun j => (Q.Ah j).lo
  let LL := fun j => (Q.Al j).lo
  decide (0 < (D.sR (c (prv i)) (c i) i).lo) && decide (0 < Q.sxl.lo) && decide (0 < Q.sy64.lo) &&
    decide (0 < (Iv.mul P (Iv.mul P (F.ly i).sg Q.ssum) (natPt P 64)).lo) && decide (0 < (Iv.mul P Q.ssum (natPt P 64)).lo) &&
    vtxOK S UL LL (fun j => (Q.gj j).hi) && vtxOK S UL LL (fun j => -(Q.gj j).lo) &&
    decide (∀ t : Fin 8, vtxOK S UL LL (fun j => (wvI P θ F C Q i t j).hi) = true ∧
      vtxOK S UL LL (fun j => -(wvI P θ F C Q i t j).lo) = true)

/-- the E-part bound at position `i` (scale `2^-P`): `max_t G_t`, or `none` if a flag fails. -/
def Epos (P : ℕ) (θ : L3W 8 63 64) (D : EIn) (F : Fwd 63 64) (C : ECtx) (c : Fin 63 → Fin 8) (i : Fin 63) : Option ℤ :=
  let Q := mkPQ P D F C c i
  if posOK P θ D F C Q c i then some ((Finset.univ.image (GtI P θ F C Q i)).max' (Finset.univ_nonempty.image _)) else none

end FiveAxioms.FC.Ev

-- ================================================================ ENuS

/-! # FC6: hypotheses of FC-DEF-E and soundness of `ν ≥ ‖Δn‖` -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

noncomputable def rMat {m : ℕ} (A : Fin 64 → Fin m → ℚ) : Matrix (Fin 64) (Fin m) ℝ := fun e r => (A e r : ℝ)
noncomputable def PVm (D : EIn) : Matrix (Fin 64) (Fin 16) ℝ := fun e r => (D.pV e r : ℝ) * (D.sV r : ℝ)

/-- everything the per-seed tables and Gram certificates provide. -/
structure EHyp (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (D : EIn) : Prop where
  gA : ∀ w : Fin 64 → ℝ, X.nrm (fun e => ∑ e', (A0m θ.toL2W e e' - ∑ r, (D.al e r : ℝ) * (D.sA r : ℝ) * (D.be e' r : ℝ)) * w e') ≤
    (D.cA : ℝ) * X.nrm w
  gQ1 : ∀ w : Fin 16 → ℝ, X.nrm (rMat D.q1 *ᵥ w) ≤ (D.cQ1 : ℝ) * X.nrm w
  gX1 : ∀ v : Fin 64 → ℝ, X.nrm ((M1m θ.toL2W - rMat D.UQ * (rMat D.q1)ᵀ) *ᵥ v) ≤ (D.c117 : ℝ) * X.nrm v
  gQV : ∀ w : Fin 16 → ℝ, X.nrm (rMat D.qV *ᵥ w) ≤ (D.cQV : ℝ) * X.nrm w
  gXV : ∀ v : Fin 64 → ℝ, X.nrm ((MVm θ - PVm D * (rMat D.qV)ᵀ) *ᵥ v) ≤ (D.cV : ℝ) * X.nrm v
  cA0 : 0 ≤ D.cA
  c1170 : 0 ≤ D.c117
  cV0 : 0 ≤ D.cV
  fqy : ∀ e r, (D.qy e r : ℝ) = cent (fun e => (D.qV e r : ℝ)) e
  fFq : ∀ e r, (D.Fq e r : ℝ) = frv θ (fun e => (D.qV e r : ℝ)) e
  fcq : ∀ r, (D.cq r : ℝ) = crv θ (fun e => (D.qV e r : ℝ))
  fFr : ∀ e t, (D.Fr e t : ℝ) = frv θ (rT θ t) e
  fcr : ∀ t, (D.cr t : ℝ) = crv θ (rT θ t)
  tal : ColTabs P θ D.al D.hal D.val
  tbe : ColTabs P θ D.be D.hbe D.vbe
  tpV : ColTabs P θ D.pV D.hpV D.vpV
  tqy : ColTabs P θ D.qy D.hqy D.vqy
  tFq : ColTabs P θ D.Fq D.hFq D.vFq
  tFr : ColTabs P θ D.Fr D.hFr D.vFr
  tpsi : ∀ x k r, Iv.mem P ((ln0 lnEps (θ.toL2W.e0 x k) ᵥ* rMat D.UQ) r) (D.psi x k r)
  tnv1 : ∀ x k, X.nrm (fun e => cent (θ.toL2W.v1 x k) e - (D.c1 e : ℝ)) ≤ (D.nv1 x k : ℝ) / 2 ^ P
  tnRa : ∀ a b i r, Iv.mem P (cdot (ln0 lnEps (θ.toL2W.R1 a b i)) D.al r) (D.nRa a b i r)
  tnPR : ∀ a b i, X.nrm (cent (θ.toL2W.R1 a b i)) ≤ (D.nPR a b i : ℝ) / 2 ^ P
  tsR : ∀ a b i, Iv.mem P (sig lnEps (θ.toL2W.R1 a b i)) (D.sR a b i)
  tnEt : ∀ a b i, X.nrm (vEt θ.toL2W V a b i) ≤ (D.nEt a b i : ℝ) / 2 ^ P

theorem mem_pt_le {x : ℝ} {z : ℤ} (h : x ≤ (z : ℝ) / 2 ^ P) (y : ℝ) (I : Iv) (hy : Iv.mem P y I) (_hx : 0 ≤ x) (hy0 : 0 ≤ y) :
    x * y ≤ ((Iv.mul P (ptI z) I).hi : ℝ) / 2 ^ P :=
  le_trans (mul_le_mul_of_nonneg_right h hy0) (iv_mem_mul (mem_ptI z) hy).2

theorem mem_one : Iv.mem P 1 (onePt P) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have := mem_ptI (P := P) (2 ^ P); push_cast at this; rwa [div_self hp.ne'] at this

theorem mem_natPt (n : ℕ) : Iv.mem P (n : ℝ) (natPt P n) := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have := mem_ptI (P := P) (n * 2 ^ P); push_cast at this; rwa [mul_div_assoc, div_self hp.ne', mul_one] at this

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D)
include hsq hA hF hD

omit hD in
theorem mem_off (i k : Fin 63) : Iv.mem P (off θ c i k) (offI (fwd P θ (mkAtoms P θ V sqd) sqd c) i k) := by
  simp only [off, offI]; split_ifs
  · simp [Iv.mem]
  · exact mem_a1 θ V sqd c hsq hA hF i k

theorem B1_sound (i : Fin 63) :
    X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤
      ((B1I P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c i).hi : ℝ) / 2 ^ P := by
  refine le_trans (gap_frame θ (rMat D.UQ) (rMat D.q1) D.cQ1 D.c117 (by exact_mod_cast hD.c1170) hD.gQ1 hD.gX1 c i) ?_
  set F := fwd P θ (mkAtoms P θ V sqd) sqd c
  set ms := ∑ k, off θ c i k
  have hms : Iv.mem P ms (sumI (offI F i)) := mem_sumI _ _ (mem_off θ V sqd c hsq hA hF i)
  have hlc : ∀ r, Iv.mem P (((fun f => ∑ k, off θ c i k * ln0 lnEps (θ.toL2W.e0 (c k) k) f -
      ms * ln0 lnEps (θ.toL2W.e0 (c (prv i)) (prv i)) f) ᵥ* rMat D.UQ) r) (lcI P D F c i r) := fun r => by
    have h := iv_mem_sub (mem_dotI _ _ _ _ (mem_off θ V sqd c hsq hA hF i) (fun k => hD.tpsi (c k) k r))
      (iv_mem_mul hms (hD.tpsi (c (prv i)) (prv i) r))
    convert h using 1
    · simp only [vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ HSub.hSub ?_ ?_
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => by ring
      · exact Finset.sum_congr rfl fun f _ => by ring
    · rfl
  have hn := mem_sqrtI (mem_sumI _ _ fun r => mem_sqI (hlc r)) (Finset.sum_nonneg fun r _ => sq_nonneg _)
  have h := iv_mem_add (mem_mulQ hn D.cQ1) (mem_mulQ hms (16 * D.c117))
  refine le_trans (le_of_eq ?_) h.2
  simp only [X.nrm]; push_cast; ring

theorem B2_sound (i : Fin 63) :
    X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤
      ((B2I P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c i).hi : ℝ) / 2 ^ P := by
  refine le_trans (gap_centre θ c i (fun e => (D.c1 e : ℝ))) ?_
  set F := fwd P θ (mkAtoms P θ V sqd) sqd c
  have hms := mem_sumI _ _ (mem_off θ V sqd c hsq hA hF i)
  have h := iv_mem_add (mem_dotI _ _ _ _ (mem_off θ V sqd c hsq hA hF i) (fun k => mem_ptI (P := P) (D.nv1 (c k) k)))
    (iv_mem_mul hms (mem_ptI (P := P) (D.nv1 (c (prv i)) (prv i))))
  refine le_trans ?_ h.2
  have hms0 : 0 ≤ ∑ k, off θ c i k := Finset.sum_nonneg fun k _ => off_nonneg θ c i k
  apply add_le_add
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hD.tnv1 _ _) (off_nonneg θ c i k)
  · exact mul_le_mul_of_nonneg_left (hD.tnv1 _ _) hms0

/-- **ν soundness.** -/
theorem nu_sound (i : Fin 63) (hR : 0 < (D.sR (c (prv i)) (c i) i).lo) :
    X.nrm (dN θ c i) ≤ ((nuI P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c i).hi : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set F := fwd P θ (mkAtoms P θ V sqd) sqd c
  set G := (minI (B1I P D F c i) (B2I P D F c i)).hi
  have hG : X.nrm (fun e => cent (θ.toL2W.h1 c i) e - cent (θ.toL2W.R1 (c (prv i)) (c i) i) e) ≤ (G : ℝ) / 2 ^ P := by
    simp only [G, minI]; push_cast; rw [← min_div_div_right hp.le]
    exact le_min (B1_sound θ V sqd c hsq hA hF D hD i) (B2_sound θ V sqd c hsq hA hF D hD i)
  refine le_trans (dN_le θ c i _ hG) ?_
  have hs2 := mem_s2 θ V sqd c hsq hA hF i
  have hpos := (fwdOK_parts θ V sqd c hsq hA hF).2.1 i
  have hX := iv_mem_add (mem_divI (mem_ptI (P := P) G) hs2 hpos)
    (iv_mem_mul (mem_ptI (P := P) (D.nPR (c (prv i)) (c i) i))
      (mem_absI (iv_mem_sub (mem_inv θ V sqd c hsq hA hF i) (mem_divI mem_one (hD.tsR _ _ _) hR))))
  have hm := mem_minI hX (mem_natPt (P := P) 16)
  refine le_trans ?_ hm.2
  push_cast
  refine min_le_min ?_ le_rfl
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (hD.tnPR _ _ _) (abs_nonneg _)

end

end FiveAxioms.FC.Ev

/-! # FC6: soundness of the score box of FC-DEF-E -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

theorem nrm_ln0 (x : Fin 64 → ℝ) :
    X.nrm (ln0 lnEps x) = Real.sqrt (sig lnEps x ^ 2 - lnEps) / sig lnEps x * 8 := by
  have hs := sig_pos x
  have he : (0 : ℝ) ≤ lnEps := by norm_num [lnEps]
  have hσ : sig lnEps x ^ 2 = X.nrm (cent x) ^ 2 / 64 + lnEps := by
    simp only [sig]; rw [Real.sq_sqrt (by positivity)]; norm_num
  have h1 : X.nrm (ln0 lnEps x) = X.nrm (cent x) / sig lnEps x := by
    simp only [X.nrm, ln0, div_pow, ← Finset.sum_div]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs.le]
  have h2 : X.nrm (cent x) = Real.sqrt (sig lnEps x ^ 2 - lnEps) * 8 := by
    have h3 : sig lnEps x ^ 2 - lnEps = (X.nrm (cent x) / 8) ^ 2 := by rw [hσ]; ring
    rw [h3, Real.sqrt_sq (div_nonneg (by simp only [X.nrm]; positivity) (by norm_num))]; ring
  rw [h1, h2]; ring

theorem mem_nnI {P : ℕ} {x : Fin 64 → ℝ} {sg : Iv} (hs : Iv.mem P (sig lnEps x) sg) (hpos : 0 < sg.lo) :
    Iv.mem P (X.nrm (ln0 lnEps x)) (nnI P sg) := by
  rw [nrm_ln0]
  have hnn : 0 ≤ sig lnEps x ^ 2 - lnEps := by
    simp only [sig]; rw [Real.sq_sqrt (by have : (0:ℝ) ≤ lnEps := by norm_num [lnEps]
                                          positivity)]
    simp only [add_sub_cancel_right]; positivity
  have := mem_mulQ (mem_divI (mem_sqrtI (iv_mem_sub (mem_sqI hs) (mem_eps (P := P))) hnn) hs hpos) 8
  exact this

theorem abs_sub_sp {P : ℕ} {x : ℝ} {I : Iv} (h : Iv.mem P x I) :
    |x - (spI I : ℝ) / 2 ^ P| ≤ ((max (I.hi - spI I) (spI I - I.lo) : ℤ) : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]; push_cast; rw [← max_div_div_right hp.le]
  set a := ((I.hi : ℝ) - spI I) / 2 ^ P
  set b := ((spI I : ℝ) - I.lo) / 2 ^ P
  have ea : a = (I.hi : ℝ) / 2 ^ P - (spI I : ℝ) / 2 ^ P := sub_div _ _ _
  have eb : b = (spI I : ℝ) / 2 ^ P - (I.lo : ℝ) / 2 ^ P := sub_div _ _ _
  have m1 := le_max_left a b
  have m2 := le_max_right a b
  constructor <;> linarith

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D)
include hsq hA hF hD

omit hsq hA hF hD in
theorem mkCtx_nal (j : Fin 63) (r : Fin 16) :
    (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nal j r = nhI P (fwd P θ (mkAtoms P θ V sqd) sqd c) D.hal D.val c j r := by
  simp [mkCtx, memo2_id]

omit hsq hA hF hD in
theorem mkCtx_nbe (j : Fin 63) (r : Fin 16) :
    (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nbe j r = nhI P (fwd P θ (mkAtoms P θ V sqd) sqd c) D.hbe D.vbe c j r := by
  simp [mkCtx, memo2_id]

omit hsq hA hF hD in
theorem mkCtx_nnj (j : Fin 63) :
    (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nnj j = nnI P ((fwd P θ (mkAtoms P θ V sqd) sqd c).l2 j).sg := by
  simp [mkCtx, memo1_id]

omit hsq hA hF hD in
theorem mkCtx_nbe' : (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nbe = nhI P (fwd P θ (mkAtoms P θ V sqd) sqd c) D.hbe D.vbe c := by
  funext j r; exact mkCtx_nbe θ V sqd c D j r

omit hsq hA hF hD in
theorem mkCtx_nal' : (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nal = nhI P (fwd P θ (mkAtoms P θ V sqd) sqd c) D.hal D.val c := by
  funext j r; exact mkCtx_nal θ V sqd c D j r

theorem mem_ctr (i j : Fin 63) :
    Iv.mem P (ctrR θ D.al D.be D.sA c i j) (ctrI P D (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c) c i j) := by
  have h := mem_dotI _ _ _ _ (fun r => mem_mulQ (iv_mem_sub (mem_nh θ V sqd c hsq hA hF D.al D.hal D.val hD.tal i r)
    (hD.tnRa (c (prv i)) (c i) i r)) (D.sA r)) (fun r => mem_nh θ V sqd c hsq hA hF D.be D.hbe D.vbe hD.tbe j r)
  have e : ctrR θ D.al D.be D.sA c i j = ∑ r, (cdot (nJ θ c i) D.al r - cdot (ln0 lnEps (θ.toL2W.R1 (c (prv i)) (c i) i)) D.al r) *
      (D.sA r : ℝ) * cdot (nJ θ c j) D.be r := by
    simp only [ctrR, dN, cdot, nJ, sub_mul, Finset.sum_sub_distrib]
  rw [e, ctrI, mkCtx_nbe' θ V sqd c D, mkCtx_nal' θ V sqd c D]
  exact h

theorem rho_sound (i j : Fin 63) (hR : 0 < (D.sR (c (prv i)) (c i) i).lo) :
    ((D.cA : ℝ) * X.nrm (dN θ c i) + X.nrm (vEt θ.toL2W V (c (prv i)) (c i) i)) * X.nrm (nJ θ c j) ≤
      ((Iv.mul P (ptI (rvI P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c i))
        ((mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nnj j)).hi : ℝ) / 2 ^ P := by
  set F := fwd P θ (mkAtoms P θ V sqd) sqd c
  have hnu := nu_sound θ V sqd c hsq hA hF D hD i hR
  have hcA : (0 : ℝ) ≤ D.cA := by exact_mod_cast hD.cA0
  have hrv : (D.cA : ℝ) * X.nrm (dN θ c i) + X.nrm (vEt θ.toL2W V (c (prv i)) (c i) i) ≤ (rvI P D F c i : ℝ) / 2 ^ P := by
    have h := iv_mem_add (mem_mulQ (mem_ptI (P := P) (nuI P D F c i).hi) D.cA) (mem_ptI (P := P) (D.nEt (c (prv i)) (c i) i))
    refine le_trans ?_ h.2
    apply add_le_add _ (hD.tnEt _ _ _)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnu hcA
  rw [mkCtx_nnj θ V sqd c D]
  exact mem_pt_le hrv _ _ (mem_nnI (mem_s2 θ V sqd c hsq hA hF j) ((fwdOK_parts θ V sqd c hsq hA hF).2.1 j))
    (add_nonneg (mul_nonneg hcA (by simp only [X.nrm]; positivity)) (by simp only [X.nrm]; positivity))
    (by simp only [X.nrm]; positivity)

/-- **score box.** -/
theorem score_box (i : Fin 63) (hR : 0 < (D.sR (c (prv i)) (c i) i).lo) : ∃ C : ℝ, ∀ j : Fin 63,
    |θ.toL2W.snet c i j - C - (spI (scI P D (fwd P θ (mkAtoms P θ V sqd) sqd c) (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c) c i j) : ℝ) / 2 ^ P| ≤
      (rpI P (rvI P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c i) ((mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c).nnj j)
        (scI P D (fwd P θ (mkAtoms P θ V sqd) sqd c) (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c) c i j) : ℝ) / 2 ^ P := by
  obtain ⟨C, hC⟩ := score_gap_bound θ V D.al D.be D.sA D.cA hD.gA c i
  refine ⟨C, fun j => ?_⟩
  have h1 := le_trans (hC j) (rho_sound θ V sqd c hsq hA hF D hD i j hR)
  have hsc := iv_mem_add (mem_sm θ V sqd c hsq hA hF i j) (mem_ctr θ V sqd c hsq hA hF D hD i j)
  have h2 := abs_sub_sp hsc
  simp only [rpI]; push_cast; rw [add_div]
  calc |θ.toL2W.snet c i j - C - (spI (scI P D _ _ c i j) : ℝ) / 2 ^ P|
      = |(θ.toL2W.snet c i j - θ.sM2 V c i j - C - ctrR θ D.al D.be D.sA c i j) +
          ((θ.sM2 V c i j + ctrR θ D.al D.be D.sA c i j) - (spI (scI P D _ _ c i j) : ℝ) / 2 ^ P)| := by ring_nf
    _ ≤ _ := le_trans (abs_add_le _ _) (add_le_add h1 (by simpa [scI] using h2))

end

end FiveAxioms.FC.Ev

/-! # FC6: the attention box of FC-DEF-E in context (`lo_ ≤ attn2 ≤ hi_`, deviations, vertex bounds) -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- shorthands for the forward pass, context data and position data of FC-DEF-E. -/
noncomputable def FF (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8) : Fwd 63 64 :=
  fwd P θ (mkAtoms P θ V sqd) sqd c
noncomputable def CC (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) : ECtx :=
  mkCtx P D (FF P θ V sqd c) c
noncomputable def QQ (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63) : PQ :=
  mkPQ P D (FF P θ V sqd c) (CC P θ V sqd D c) c i

theorem posOK_parts {P : ℕ} {θ : L3W 8 63 64} {D : EIn} {F : Fwd 63 64} {C : ECtx} {Q : PQ} {c : Fin 63 → Fin 8} {i : Fin 63}
    (h : posOK P θ D F C Q c i = true) :
    0 < (D.sR (c (prv i)) (c i) i).lo ∧ 0 < Q.sxl.lo ∧ 0 < Q.sy64.lo ∧
      0 < (Iv.mul P (Iv.mul P (F.ly i).sg Q.ssum) (natPt P 64)).lo ∧ 0 < (Iv.mul P Q.ssum (natPt P 64)).lo ∧
      vtxOK (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Al j).lo) (fun j => (Q.gj j).hi) = true ∧
      vtxOK (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Al j).lo) (fun j => -(Q.gj j).lo) = true ∧
      ∀ t : Fin 8, vtxOK (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Al j).lo) (fun j => (wvI P θ F C Q i t j).hi) = true ∧
        vtxOK (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Al j).lo) (fun j => -(wvI P θ F C Q i t j).lo) = true := by
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)

theorem QQ_sp : (QQ P θ V sqd D c i).sp = fun j => spI (scI P D (FF P θ V sqd c) (CC P θ V sqd D c) c i j) := by
  funext j; simp [QQ, mkPQ, memo1_id]

theorem QQ_rp : (QQ P θ V sqd D c i).rp = fun j => rpI P (rvI P D (FF P θ V sqd c) c i) ((CC P θ V sqd D c).nnj j)
    (scI P D (FF P θ V sqd c) (CC P θ V sqd D c) c i j) := by
  funext j; simp [QQ, mkPQ, memo1_id]

theorem QQ_Al : (QQ P θ V sqd D c i).Al = AloI P (QQ P θ V sqd D c i).sp (QQ P θ V sqd D c i).rp i := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_Ah : (QQ P θ V sqd D c i).Ah = AhiI P (QQ P θ V sqd D c i).sp (QQ P θ V sqd D c i).rp i := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_hi (j : Fin 63) : (QQ P θ V sqd D c i).hi_ j =
    hiA P (QQ P θ V sqd D c i).Al (QQ P θ V sqd D c i).Ah (sumI (QQ P θ V sqd D c i).Al) j := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_lo (j : Fin 63) : (QQ P θ V sqd D c i).lo_ j =
    loA P (QQ P θ V sqd D c i).Al (QQ P θ V sqd D c i).Ah (sumI (QQ P θ V sqd D c i).Ah) j := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_pu (j : Fin 63) : (QQ P θ V sqd D c i).pu j = max ((QQ P θ V sqd D c i).hi_ j - ((FF P θ V sqd c).am i j).lo) 0 := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_pd (j : Fin 63) : (QQ P θ V sqd D c i).pd j = max (((FF P θ V sqd c).am i j).hi - (QQ P θ V sqd D c i).lo_ j) 0 := by
  simp [QQ, mkPQ, memo1_id]

theorem QQ_dev (j : Fin 63) : (QQ P θ V sqd D c i).dev j = max ((QQ P θ V sqd D c i).pu j) ((QQ P θ V sqd D c i).pd j) := by
  simp [QQ, mkPQ, memo1_id]

end

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D) (i : Fin 63) (hR : 0 < (D.sR (c (prv i)) (c i) i).lo)
include hsq hA hF hD hR

theorem box_QQ : ∃ C0 : ℝ, ∀ j : Fin 63, |θ.toL2W.snet c i j - C0 - ((QQ P θ V sqd D c i).sp j : ℝ) / 2 ^ P| ≤
    ((QQ P θ V sqd D c i).rp j : ℝ) / 2 ^ P := by
  obtain ⟨C0, h⟩ := score_box θ V sqd c hsq hA hF D hD i hR
  exact ⟨C0, fun j => by rw [QQ_sp, QQ_rp]; exact h j⟩

theorem attn_QQ (j : Fin 63) (hj : j ≤ i) :
    ((QQ P θ V sqd D c i).lo_ j : ℝ) / 2 ^ P ≤ θ.attn2 c i j ∧ θ.attn2 c i j ≤ ((QQ P θ V sqd D c i).hi_ j : ℝ) / 2 ^ P := by
  obtain ⟨C0, h⟩ := box_QQ θ V sqd c hsq hA hF D hD i hR
  have := attn_box (θ.toL2W.snet c) C0 _ _ i (fun j _ => h j) j hj
  rw [QQ_lo, QQ_hi, QQ_Al, QQ_Ah]; exact this

theorem dA_up (j : Fin 63) (hj : j ≤ i) :
    θ.attn2 c i j - csm (θ.sM2 V c) i j ≤ ((QQ P θ V sqd D c i).pu j : ℝ) / 2 ^ P := by
  have h1 := (attn_QQ θ V sqd c hsq hA hF D hD i hR j hj).2
  have h2 := (mem_am θ V sqd c hsq hA hF i j).1
  rw [QQ_pu]; push_cast; rw [← max_div_div_right (by positivity), sub_div, zero_div]
  exact le_trans (by simp only [FF] at *; linarith) (le_max_left _ _)

theorem dA_dn (j : Fin 63) (hj : j ≤ i) :
    csm (θ.sM2 V c) i j - θ.attn2 c i j ≤ ((QQ P θ V sqd D c i).pd j : ℝ) / 2 ^ P := by
  have h1 := (attn_QQ θ V sqd c hsq hA hF D hD i hR j hj).1
  have h2 := (mem_am θ V sqd c hsq hA hF i j).2
  rw [QQ_pd]; push_cast; rw [← max_div_div_right (by positivity), sub_div, zero_div]
  exact le_trans (by simp only [FF] at *; linarith) (le_max_left _ _)

theorem dA_abs (j : Fin 63) (hj : j ≤ i) :
    |θ.attn2 c i j - csm (θ.sM2 V c) i j| ≤ ((QQ P θ V sqd D c i).dev j : ℝ) / 2 ^ P := by
  rw [QQ_dev]; push_cast; rw [← max_div_div_right (by positivity)]
  have h1 := dA_up θ V sqd c hsq hA hF D hD i hR j hj
  have h2 := dA_dn θ V sqd c hsq hA hF D hD i hR j hj
  rw [abs_le]; constructor
  · have := le_max_right (((QQ P θ V sqd D c i).pu j : ℝ) / 2 ^ P) (((QQ P θ V sqd D c i).pd j : ℝ) / 2 ^ P); linarith
  · exact le_trans h1 (le_max_left _ _)

theorem vtx_QQ (w : Fin 63 → ℤ)
    (hok : vtxOK (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).lo) w = true) :
    ∑ j ∈ kS i, θ.attn2 c i j * ((w j : ℝ) / 2 ^ P) ≤
      (vtxUp (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Ah j).hi)
        (fun j => ((QQ P θ V sqd D c i).Al j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).hi) w : ℝ) / 2 ^ P := by
  obtain ⟨C0, h⟩ := box_QQ θ V sqd c hsq hA hF D hD i hR
  rw [QQ_Al, QQ_Ah] at hok ⊢
  exact attn_vtx (θ.toL2W.snet c) C0 _ _ i (fun j _ => h j) w hok

end

end FiveAxioms.FC.Ev

-- ================================================================ EhD

/-! # FC6: soundness of `nPD ≥ ‖∑ (attn2 − am) cent V‖` (hD of `fc5_point`) -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- total-variation split: with `∑ a = ∑ b = 1`, `a, b ≥ 0`, `a − b ≤ pu`, `b − a ≤ pd`, `0 ≤ n ≤ mv`. -/
theorem tv_split {ι : Type*} (S : Finset ι) (a b pu pd n : ι → ℝ) (mv : ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hb : ∀ j ∈ S, 0 ≤ b j) (hsa : ∑ j ∈ S, a j = 1) (hsb : ∑ j ∈ S, b j = 1)
    (hu : ∀ j ∈ S, a j - b j ≤ pu j) (hd : ∀ j ∈ S, b j - a j ≤ pd j) (hu0 : ∀ j ∈ S, 0 ≤ pu j) (hd0 : ∀ j ∈ S, 0 ≤ pd j)
    (hn : ∀ j ∈ S, 0 ≤ n j) (hmv : ∀ j ∈ S, n j ≤ mv) (hmv0 : 0 ≤ mv) :
    ∑ j ∈ S, |a j - b j| * n j ≤
      min (∑ j ∈ S, pu j * n j) (min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) * mv) +
        min (∑ j ∈ S, pd j * n j) (min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) * mv) := by
  set p : ι → ℝ := fun j => max (a j - b j) 0
  set q : ι → ℝ := fun j => max (b j - a j) 0
  have habs : ∀ j, |a j - b j| = p j + q j := fun j => by
    simp only [p, q]; rcases le_total (a j) (b j) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hpq : ∑ j ∈ S, p j = ∑ j ∈ S, q j := by
    have : ∑ j ∈ S, (p j - q j) = 0 := by
      have e : ∀ j, p j - q j = a j - b j := fun j => by
        simp only [p, q]; rcases le_total (a j) (b j) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      simp only [e, Finset.sum_sub_distrib, hsa, hsb, sub_self]
    rw [Finset.sum_sub_distrib] at this; linarith
  have hp0 : ∀ j, 0 ≤ p j := fun j => le_max_right _ _
  have hq0 : ∀ j, 0 ≤ q j := fun j => le_max_right _ _
  have hpu : ∀ j ∈ S, p j ≤ pu j := fun j hj => max_le (hu j hj) (hu0 j hj)
  have hqd : ∀ j ∈ S, q j ≤ pd j := fun j hj => max_le (hd j hj) (hd0 j hj)
  have hT : ∑ j ∈ S, p j ≤ min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) := by
    refine le_min ?_ (le_min (Finset.sum_le_sum hpu) (hpq ▸ Finset.sum_le_sum hqd))
    rw [← hsa]; exact Finset.sum_le_sum fun j hj => max_le (by linarith [hb j hj]) (ha j hj)
  have hT' : ∑ j ∈ S, q j ≤ min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) := hpq ▸ hT
  have k1 : ∀ (r : ι → ℝ) (R : ι → ℝ), (∀ j, 0 ≤ r j) → (∀ j ∈ S, r j ≤ R j) →
      ∑ j ∈ S, r j ≤ min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) →
      ∑ j ∈ S, r j * n j ≤ min (∑ j ∈ S, R j * n j) (min 1 (min (∑ j ∈ S, pu j) (∑ j ∈ S, pd j)) * mv) := by
    intro r R hr hR hs
    refine le_min (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hR j hj) (hn j hj)) ?_
    calc ∑ j ∈ S, r j * n j ≤ ∑ j ∈ S, r j * mv := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmv j hj) (hr j)
      _ = (∑ j ∈ S, r j) * mv := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hmv0
  calc ∑ j ∈ S, |a j - b j| * n j = ∑ j ∈ S, p j * n j + ∑ j ∈ S, q j * n j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [habs]; ring
    _ ≤ _ := add_le_add (k1 p pu hp0 hpu hT) (k1 q pd hq0 hqd hT')

theorem csm_zero {T : ℕ} (s : Fin T → Fin T → ℝ) (i j : Fin T) (h : ¬ j ≤ i) : csm s i j = 0 := by
  simp [csm, h]

theorem csm_sum_kS (s : Fin 63 → Fin 63 → ℝ) (i : Fin 63) : ∑ j ∈ kS i, csm s i j = 1 := by
  rw [← csm_sum s i]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  exact csm_zero s i j fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem sum_kS (f : Fin 63 → ℝ) (i : Fin 63) (h : ∀ j, ¬ j ≤ i → f j = 0) : ∑ j, f j = ∑ j ∈ kS i, f j :=
  (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h j fun h' => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).symm

theorem cdiv_ge {P : ℕ} (n : ℤ) : (n : ℝ) / 2 ^ P / 2 ^ P ≤ (cdivI n (2 ^ P) : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have := le_cdivI n (2 ^ P) (by positivity); push_cast at this
  exact div_le_div_of_nonneg_right this hp.le

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)

theorem QQ_nvh (j : Fin 63) : (QQ P θ V sqd D c i).nvh j =
    ((mulQ (sqrtI P (sumI fun r => sqI P (Iv.sub ((CC P θ V sqd D c).phi j r)
      (dotI P ((FF P θ V sqd c).am i) (fun k => (CC P θ V sqd D c).phi k r))))) D.cQV).add (ofQ P (8 * D.cV))).hi := by
  simp [QQ, mkPQ, memo1_id, memo2_id]

theorem QQ_nPD : (QQ P θ V sqd D c i).nPD =
    min (cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).pu j * (QQ P θ V sqd D c i).nvh j) (2 ^ P))
      (cdivI (min (2 ^ P) (min (∑ j ∈ kS i, (QQ P θ V sqd D c i).pu j) (∑ j ∈ kS i, (QQ P θ V sqd D c i).pd j)) *
        ((kS i).image (QQ P θ V sqd D c i).nvh).max' ((kS_ne i).image _)) (2 ^ P)) +
    min (cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).pd j * (QQ P θ V sqd D c i).nvh j) (2 ^ P))
      (cdivI (min (2 ^ P) (min (∑ j ∈ kS i, (QQ P θ V sqd D c i).pu j) (∑ j ∈ kS i, (QQ P θ V sqd D c i).pd j)) *
        ((kS i).image (QQ P θ V sqd D c i).nvh).max' ((kS_ne i).image _)) (2 ^ P)) := by
  simp only [QQ, mkPQ, memo1_id]

theorem CC_phi (j : Fin 63) (r : Fin 16) :
    (CC P θ V sqd D c).phi j r = mulQ (nhI P (FF P θ V sqd c) D.hpV D.vpV c j r) (D.sV r) := by
  simp [CC, mkCtx, memo2_id]

end

/-- `φ_j = n_j PV`, `φ̄ = ∑ am_j φ_j`. -/
noncomputable def phiR (θ : L3W 8 63 64) (D : EIn) (c : Fin 63 → Fin 8) (j : Fin 63) : Fin 16 → ℝ := nJ θ c j ᵥ* PVm D
noncomputable def phibR (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63) : Fin 16 → ℝ :=
  fun r => ∑ j, csm (θ.sM2 V c) i j * phiR θ D c j r

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D)
include hsq hA hF hD

theorem mem_phi (j : Fin 63) (r : Fin 16) : Iv.mem P (phiR θ D c j r) ((CC P θ V sqd D c).phi j r) := by
  rw [CC_phi]
  have := mem_mulQ (mem_nh θ V sqd c hsq hA hF D.pV D.hpV D.vpV hD.tpV j r) (D.sV r)
  convert this using 1
  · simp only [phiR, PVm, vecMul, dotProduct, cdot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rfl

theorem mem_dphi (i j : Fin 63) (r : Fin 16) : Iv.mem P (phiR θ D c j r - phibR θ V D c i r)
    (Iv.sub ((CC P θ V sqd D c).phi j r) (dotI P ((FF P θ V sqd c).am i) (fun k => (CC P θ V sqd D c).phi k r))) :=
  iv_mem_sub (mem_phi θ V sqd c hsq hA hF D hD j r)
    (mem_dotI _ _ _ _ (mem_am θ V sqd c hsq hA hF i) (fun k => mem_phi θ V sqd c hsq hA hF D hD k r))

theorem nvd_QQ (i j : Fin 63) :
    X.nrm (fun e => cent (Vj θ c j) e - (rMat D.qV *ᵥ phibR θ V D c i + cvb θ) e) ≤ ((QQ P θ V sqd D c i).nvh j : ℝ) / 2 ^ P := by
  have hcV : (0 : ℝ) ≤ D.cV := by exact_mod_cast hD.cV0
  refine le_trans (nvd_le θ (PVm D) (rMat D.qV) D.cQV D.cV hcV hD.gQV hD.gXV c j (phibR θ V D c i)) ?_
  rw [QQ_nvh]
  have hn := mem_sqrtI (mem_sumI _ _ fun r => mem_sqI (mem_dphi θ V sqd c hsq hA hF D hD i j r))
    (Finset.sum_nonneg fun r _ => sq_nonneg _)
  have h := iv_mem_add (mem_mulQ hn D.cQV) (mem_ofQ (P := P) (8 * D.cV))
  refine le_trans (le_of_eq ?_) h.2
  simp only [X.nrm, phiR]; push_cast; ring

set_option maxHeartbeats 2000000 in
/-- **hD.** -/
theorem hD_QQ (i : Fin 63) (hR : 0 < (D.sR (c (prv i)) (c i) i).lo) :
    X.nrm (fun e => ∑ j, dA θ V c i j * cent (Vj θ c j) e) ≤ ((QQ P θ V sqd D c i).nPD : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  set Q := QQ P θ V sqd D c i
  have hz : ∀ j, ¬ j ≤ i → dA θ V c i j = 0 := fun j h => by
    simp only [dA, L3W.attn2, csm_zero _ _ _ h, sub_zero]
  have e1 : (fun e => ∑ j, dA θ V c i j * cent (Vj θ c j) e) = fun e => ∑ j ∈ kS i, dA θ V c i j * cent (Vj θ c j) e := by
    funext e; exact sum_kS _ i fun j h => by rw [hz j h, zero_mul]
  have h0 : ∑ j ∈ kS i, dA θ V c i j = 0 := by
    simp only [dA, Finset.sum_sub_distrib, L3W.attn2, csm_sum_kS, sub_self]
  rw [e1]
  refine le_trans (vec_sum_le (kS i) (dA θ V c i) (fun j => cent (Vj θ c j)) (rMat D.qV *ᵥ phibR θ V D c i + cvb θ) h0) ?_
  have hnv : ∀ j ∈ kS i, |dA θ V c i j| * X.nrm (fun e => cent (Vj θ c j) e - (rMat D.qV *ᵥ phibR θ V D c i + cvb θ) e) ≤
      |dA θ V c i j| * ((Q.nvh j : ℝ) / 2 ^ P) := fun j _ =>
    mul_le_mul_of_nonneg_left (nvd_QQ θ V sqd c hsq hA hF D hD i j) (abs_nonneg _)
  refine le_trans (Finset.sum_le_sum hnv) ?_
  have hR' := hR
  set mv := ((kS i).image Q.nvh).max' ((kS_ne i).image _)
  have hn0 : ∀ j ∈ kS i, (0 : ℝ) ≤ (Q.nvh j : ℝ) / 2 ^ P := fun j _ =>
    le_trans (by simp only [X.nrm]; positivity) (nvd_QQ θ V sqd c hsq hA hF D hD i j)
  have hmv : ∀ j ∈ kS i, (Q.nvh j : ℝ) / 2 ^ P ≤ (mv : ℝ) / 2 ^ P := fun j hj =>
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)) hp.le
  have hpu0 : ∀ j ∈ kS i, (0 : ℝ) ≤ (Q.pu j : ℝ) / 2 ^ P := fun j _ => by
    rw [QQ_pu]; exact div_nonneg (by exact_mod_cast le_max_right _ _) hp.le
  have hpd0 : ∀ j ∈ kS i, (0 : ℝ) ≤ (Q.pd j : ℝ) / 2 ^ P := fun j _ => by
    rw [QQ_pd]; exact div_nonneg (by exact_mod_cast le_max_right _ _) hp.le
  have hjS : ∀ j ∈ kS i, j ≤ i := fun j hj => (Finset.mem_filter.1 hj).2
  have ht := tv_split (kS i) (θ.attn2 c i) (csm (θ.sM2 V c) i) (fun j => (Q.pu j : ℝ) / 2 ^ P) (fun j => (Q.pd j : ℝ) / 2 ^ P)
    (fun j => (Q.nvh j : ℝ) / 2 ^ P) ((mv : ℝ) / 2 ^ P)
    (fun j _ => csm_nonneg _ _ _) (fun j _ => csm_nonneg _ _ _) (csm_sum_kS _ i) (csm_sum_kS _ i)
    (fun j hj => dA_up θ V sqd c hsq hA hF D hD i hR j (hjS j hj)) (fun j hj => dA_dn θ V sqd c hsq hA hF D hD i hR j (hjS j hj))
    hpu0 hpd0 hn0 hmv (le_trans (hn0 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl i⟩)) (hmv i (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl i⟩)))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by simp only [dA])) (le_trans ht ?_)
  rw [QQ_nPD]
  have hT : min (1 : ℝ) (min (∑ j ∈ kS i, (Q.pu j : ℝ) / 2 ^ P) (∑ j ∈ kS i, (Q.pd j : ℝ) / 2 ^ P)) * ((mv : ℝ) / 2 ^ P) =
      ((min (2 ^ P) (min (∑ j ∈ kS i, Q.pu j) (∑ j ∈ kS i, Q.pd j)) * mv : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
    have e2 : ((min (2 ^ P : ℝ) (min (∑ j ∈ kS i, (Q.pu j : ℝ)) (∑ j ∈ kS i, (Q.pd j : ℝ))))) / 2 ^ P =
        min 1 (min (∑ j ∈ kS i, (Q.pu j : ℝ) / 2 ^ P) (∑ j ∈ kS i, (Q.pd j : ℝ) / 2 ^ P)) := by
      rw [← min_div_div_right hp.le, ← min_div_div_right hp.le, div_self hp.ne', Finset.sum_div, Finset.sum_div]
    push_cast; rw [← e2]; ring
  have hS : ∀ f : Fin 63 → ℤ, ∑ j ∈ kS i, (f j : ℝ) / 2 ^ P * ((Q.nvh j : ℝ) / 2 ^ P) =
      ((∑ j ∈ kS i, f j * Q.nvh j : ℤ) : ℝ) / 2 ^ P / 2 ^ P := fun f => by
    push_cast; rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hT, hS, hS]
  rw [Int.cast_add, Int.cast_min, Int.cast_min, add_div, ← min_div_div_right hp.le, ← min_div_div_right hp.le]
  exact add_le_add (min_le_min (cdiv_ge _) (cdiv_ge _)) (min_le_min (cdiv_ge _) (cdiv_ge _))

end

end FiveAxioms.FC.Ev

/-! # FC6: soundness of `Lab ≥ |∑ (attn2 − am) gJ|` (hL of `fc5_point`) -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- two-sided form of `attn_lin_upper`. -/
theorem lin_two {ι : Type*} (S : Finset ι) (a a' wt e dev werr : ι → ℝ) (Uu Lu Ud Ld : ℝ)
    (hUu : ∑ j ∈ S, a j * wt j ≤ Uu) (hLu : Lu ≤ ∑ j ∈ S, a' j * wt j)
    (hUd : ∑ j ∈ S, a j * (-wt j) ≤ Ud) (hLd : Ld ≤ ∑ j ∈ S, a' j * (-wt j))
    (hdev : ∀ j ∈ S, |a j - a' j| ≤ dev j) (he : ∀ j ∈ S, |e j| ≤ werr j) :
    |∑ j ∈ S, (a j - a' j) * (wt j + e j)| ≤
      max (Uu - Lu + ∑ j ∈ S, dev j * werr j) (Ud - Ld + ∑ j ∈ S, dev j * werr j) := by
  have h1 := attn_lin_upper S a a' wt e dev werr Uu Lu hUu hLu hdev he
  have h2 := attn_lin_upper S a a' (fun j => -wt j) (fun j => -e j) dev werr Ud Ld hUd hLd hdev
    (fun j hj => by rw [abs_neg]; exact he j hj)
  have e2 : ∑ j ∈ S, (a j - a' j) * (-wt j + -e j) = -∑ j ∈ S, (a j - a' j) * (wt j + e j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2] at h2
  rw [abs_le]; constructor
  · have := le_max_right (Uu - Lu + ∑ j ∈ S, dev j * werr j) (Ud - Ld + ∑ j ∈ S, dev j * werr j); linarith
  · exact le_trans h1 (le_max_left _ _)

theorem nrm_cent_eq (x : Fin 64 → ℝ) : X.nrm (cent x) = Real.sqrt ((sig lnEps x ^ 2 - lnEps) * 64) := by
  have hσ : sig lnEps x ^ 2 = X.nrm (cent x) ^ 2 / 64 + lnEps := by
    simp only [sig]; rw [Real.sq_sqrt (by have : (0:ℝ) ≤ lnEps := by norm_num [lnEps]
                                          positivity)]; norm_num
  rw [show (sig lnEps x ^ 2 - lnEps) * 64 = X.nrm (cent x) ^ 2 by rw [hσ]; ring, Real.sqrt_sq (by simp only [X.nrm]; positivity)]

theorem dev_err_le {P : ℕ} (S : Finset (Fin 63)) (dev : Fin 63 → ℤ) (w : ℤ) :
    ∑ j ∈ S, (dev j : ℝ) / 2 ^ P * ((w : ℝ) / 2 ^ P) ≤ (cdivI (∑ j ∈ S, dev j * w) (2 ^ P) : ℝ) / 2 ^ P := by
  refine le_trans (le_of_eq ?_) (cdiv_ge _)
  push_cast; rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring

/-- the value direction `Y = cent(y) QV`. -/
noncomputable def YR (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63) : Fin 16 → ℝ :=
  cent (θ.hM2 V c i) ᵥ* rMat D.qV

def YI (P : ℕ) (D : EIn) (F : Fwd 63 64) (C : ECtx) (i : Fin 63) (r : Fin 16) : Iv :=
  (C.qyp i r).add (dotI P (F.am i) (fun j => (C.nFq j r).add (ofQ P (D.cq r))))

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)

theorem QQ_gj (j : Fin 63) : (QQ P θ V sqd D c i).gj j = dotI P (YI P D (FF P θ V sqd c) (CC P θ V sqd D c) i)
    (fun r => Iv.sub ((CC P θ V sqd D c).phi j r) (dotI P ((FF P θ V sqd c).am i) (fun k => (CC P θ V sqd D c).phi k r))) := by
  simp [QQ, mkPQ, memo1_id, memo2_id]; rfl

theorem QQ_gj' : (QQ P θ V sqd D c i).gj = fun j => dotI P (YI P D (FF P θ V sqd c) (CC P θ V sqd D c) i)
    (fun r => Iv.sub ((CC P θ V sqd D c).phi j r) (dotI P ((FF P θ V sqd c).am i) (fun k => (CC P θ V sqd D c).phi k r))) := by
  funext j; exact QQ_gj θ V sqd D c i j

theorem QQ_gerr : (QQ P θ V sqd D c i).gerr =
    (mulQ (sqrtI P (Iv.mul P (Iv.sub (sqI P ((FF P θ V sqd c).ly i).sg) (epsI P)) (natPt P 64))) (8 * D.cV)).hi := by
  simp [QQ, mkPQ]

theorem QQ_base : (QQ P θ V sqd D c i).base = dotI P ((FF P θ V sqd c).am i) (QQ P θ V sqd D c i).gj := by
  simp [QQ, mkPQ, memo1_id, memo2_id]

theorem QQ_Lab : (QQ P θ V sqd D c i).Lab =
    max (vtxUp (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Ah j).hi)
          (fun j => ((QQ P θ V sqd D c i).Al j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).hi) (fun j => ((QQ P θ V sqd D c i).gj j).hi) -
          (QQ P θ V sqd D c i).base.lo + cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).dev j * (QQ P θ V sqd D c i).gerr) (2 ^ P))
      (vtxUp (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Ah j).hi)
          (fun j => ((QQ P θ V sqd D c i).Al j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).hi) (fun j => -((QQ P θ V sqd D c i).gj j).lo) +
          (QQ P θ V sqd D c i).base.hi + cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).dev j * (QQ P θ V sqd D c i).gerr) (2 ^ P)) := by
  simp only [QQ, mkPQ, memo1_id, memo2_id]

theorem CC_qyp (j : Fin 63) (r : Fin 16) : (CC P θ V sqd D c).qyp j r = h1projI P (FF P θ V sqd c) D.hqy D.vqy c j r := by
  simp [CC, mkCtx, memo2_id]

theorem CC_nFq (j : Fin 63) (r : Fin 16) : (CC P θ V sqd D c).nFq j r = nhI P (FF P θ V sqd c) D.hFq D.vFq c j r := by
  simp [CC, mkCtx, memo2_id]

end

theorem cent_hM2 (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (c : Fin 63 → Fin 8) (i : Fin 63) :
    cent (θ.hM2 V c i) = fun e => cent (θ.toL2W.h1 c i) e + ∑ j, csm (θ.sM2 V c) i j * cent (Vj θ c j) e := by
  funext e
  have : θ.hM2 V c i = fun e => θ.toL2W.h1 c i e + (fun e => ∑ j, csm (θ.sM2 V c) i j * Vj θ c j e) e := rfl
  rw [this, cent_add, cent_sum]

theorem cdot_cent_cent (x : Fin 64 → ℝ) (q : Fin 64 → Fin 16 → ℚ) (qy : Fin 64 → Fin 16 → ℚ)
    (h : ∀ e r, (qy e r : ℝ) = cent (fun e => (q e r : ℝ)) e) (r : Fin 16) :
    cdot (cent x) qy r = cdot (cent x) q r := by
  simp only [cdot, h, cent, X.mean, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have := sum_cent x (by norm_num); simp only [cent, X.mean] at this
  rw [← Finset.sum_mul, this, zero_mul, sub_zero]

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D)
include hsq hA hF hD

theorem mem_Y (i : Fin 63) (r : Fin 16) : Iv.mem P (YR θ V D c i r) (YI P D (FF P θ V sqd c) (CC P θ V sqd D c) i r) := by
  have e : YR θ V D c i r = cdot (cent (θ.toL2W.h1 c i)) D.qy r +
      ∑ j, csm (θ.sM2 V c) i j * (cdot (nJ θ c j) D.Fq r + (D.cq r : ℝ)) := by
    have hv : ∀ j, cdot (cent (Vj θ c j)) D.qV r = cdot (nJ θ c j) D.Fq r + (D.cq r : ℝ) := fun j => by
      have := dir_Vj θ (fun e => (D.qV e r : ℝ)) c j
      simp only [dotProduct] at this
      simp only [cdot, hD.fFq, hD.fcq]
      rw [← this]; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    have e0 : YR θ V D c i r = cdot (cent (θ.toL2W.h1 c i)) D.qV r + ∑ j, csm (θ.sM2 V c) i j * cdot (cent (Vj θ c j)) D.qV r := by
      simp only [YR, vecMul, dotProduct, rMat, cent_hM2, add_mul, Finset.sum_add_distrib, cdot]
      refine congrArg₂ (· + ·) rfl ?_
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
    rw [e0, ← cdot_cent_cent _ D.qV D.qy hD.fqy r]
    simp only [hv]
  rw [e, YI]
  refine iv_mem_add ?_ (mem_dotI _ _ _ _ (mem_am θ V sqd c hsq hA hF i) fun j => iv_mem_add ?_ (mem_ofQ _))
  · rw [CC_qyp]; exact mem_h1proj θ V sqd c hsq hA hF D.qy D.hqy D.vqy hD.tqy i r
  · rw [CC_nFq]; exact mem_nh θ V sqd c hsq hA hF D.Fq D.hFq D.vFq hD.tFq j r

/-- `gj_j ∋ Y · (φ_j − φ̄)`. -/
theorem mem_gj (i j : Fin 63) :
    Iv.mem P (YR θ V D c i ⬝ᵥ fun r => phiR θ D c j r - phibR θ V D c i r) ((QQ P θ V sqd D c i).gj j) := by
  rw [QQ_gj]
  exact mem_dotI _ _ _ _ (mem_Y θ V sqd c hsq hA hF D hD i) (mem_dphi θ V sqd c hsq hA hF D hD i j)

theorem gerr_QQ (i j : Fin 63) :
    |cent (θ.hM2 V c i) ⬝ᵥ ((MVm θ - PVm D * (rMat D.qV)ᵀ)ᵀ *ᵥ nJ θ c j)| ≤ ((QQ P θ V sqd D c i).gerr : ℝ) / 2 ^ P := by
  have hcV : (0 : ℝ) ≤ D.cV := by exact_mod_cast hD.cV0
  refine le_trans (gerr_le θ V (PVm D) (rMat D.qV) D.cV hcV hD.gXV c i j) ?_
  rw [QQ_gerr, nrm_cent_eq]
  have hnn : 0 ≤ (sig lnEps (θ.hM2 V c i) ^ 2 - lnEps) * 64 := by
    apply mul_nonneg _ (by norm_num)
    simp only [sig]; rw [Real.sq_sqrt (by have : (0:ℝ) ≤ lnEps := by norm_num [lnEps]
                                          positivity)]
    simp only [add_sub_cancel_right]; positivity
  have h := mem_mulQ (mem_sqrtI (iv_mem_mul (iv_mem_sub (mem_sqI (mem_sy θ V sqd c hsq hA hF i)) (mem_eps (P := P)))
    (mem_natPt (P := P) 64)) hnn) (8 * D.cV)
  refine le_trans (le_of_eq ?_) h.2
  push_cast; ring

/-- **hL.** -/
theorem hL_QQ (i : Fin 63) (hok : posOK P θ D (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) c i = true) :
    |∑ j, dA θ V c i j * gJ θ V c i j| ≤ ((QQ P θ V sqd D c i).Lab : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨hR, -, -, -, -, hv1, hv2, -⟩ := posOK_parts hok
  set Q := QQ P θ V sqd D c i
  obtain ⟨K, hK⟩ := gJ_split θ V (PVm D) (rMat D.qV) c i (phibR θ V D c i)
  set g : Fin 63 → ℝ := fun j => YR θ V D c i ⬝ᵥ fun r => phiR θ D c j r - phibR θ V D c i r
  set er : Fin 63 → ℝ := fun j => cent (θ.hM2 V c i) ⬝ᵥ ((MVm θ - PVm D * (rMat D.qV)ᵀ)ᵀ *ᵥ nJ θ c j)
  have hz : ∀ j, ¬ j ≤ i → dA θ V c i j = 0 := fun j h => by
    simp only [dA, L3W.attn2, csm_zero _ _ _ h, sub_zero]
  have h0 : ∑ j ∈ kS i, dA θ V c i j = 0 := by
    simp only [dA, Finset.sum_sub_distrib, L3W.attn2, csm_sum_kS, sub_self]
  have e1 : ∑ j, dA θ V c i j * gJ θ V c i j = ∑ j ∈ kS i, (θ.attn2 c i j - csm (θ.sM2 V c) i j) * (g j + er j) := by
    rw [sum_kS _ i fun j h => by rw [hz j h, zero_mul]]
    have : ∑ j ∈ kS i, dA θ V c i j * gJ θ V c i j = ∑ j ∈ kS i, dA θ V c i j * (g j + er j) + (∑ j ∈ kS i, dA θ V c i j) * K := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hK j]; simp only [g, er, YR, phiR]; ring
    rw [this, h0, zero_mul, add_zero]; rfl
  rw [e1]
  have hjS : ∀ j ∈ kS i, j ≤ i := fun j hj => (Finset.mem_filter.1 hj).2
  have hamS : ∀ (w : Fin 63 → ℝ), ∑ j, csm (θ.sM2 V c) i j * w j = ∑ j ∈ kS i, csm (θ.sM2 V c) i j * w j := fun w =>
    sum_kS _ i fun j h => by rw [csm_zero _ _ _ h, zero_mul]
  have hbase : Iv.mem P (∑ j ∈ kS i, csm (θ.sM2 V c) i j * g j) Q.base := by
    rw [QQ_base, ← hamS]; exact mem_dotI _ _ _ _ (mem_am θ V sqd c hsq hA hF i) (mem_gj θ V sqd c hsq hA hF D hD i)
  have hlt := lin_two (kS i) (θ.attn2 c i) (csm (θ.sM2 V c) i) g er (fun j => (Q.dev j : ℝ) / 2 ^ P) (fun _ => (Q.gerr : ℝ) / 2 ^ P)
    _ _ _ _
    (le_trans (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mem_gj θ V sqd c hsq hA hF D hD i j).2 (csm_nonneg _ _ _))
      (vtx_QQ θ V sqd c hsq hA hF D hD i hR _ hv1)) hbase.1
    (le_trans (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (show -g j ≤ ((-(Q.gj j).lo : ℤ) : ℝ) / 2 ^ P by
        push_cast; rw [neg_div]; exact neg_le_neg (mem_gj θ V sqd c hsq hA hF D hD i j).1) (csm_nonneg _ _ _))
      (vtx_QQ θ V sqd c hsq hA hF D hD i hR _ hv2))
    (show -((Q.base.hi : ℝ) / 2 ^ P) ≤ ∑ j ∈ kS i, csm (θ.sM2 V c) i j * -g j by
      rw [show ∑ j ∈ kS i, csm (θ.sM2 V c) i j * -g j = -∑ j ∈ kS i, csm (θ.sM2 V c) i j * g j by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
      exact neg_le_neg hbase.2)
    (fun j hj => dA_abs θ V sqd c hsq hA hF D hD i hR j (hjS j hj)) (fun j _ => gerr_QQ θ V sqd c hsq hA hF D hD i j)
  refine le_trans hlt ?_
  have hd := dev_err_le (P := P) (kS i) Q.dev Q.gerr
  rw [QQ_Lab]; push_cast
  rw [← max_div_div_right hp.le, add_div, add_div, sub_div, add_div]
  apply max_le_max
  · push_cast at hd; linarith
  · push_cast at hd; linarith

end

end FiveAxioms.FC.Ev

-- ================================================================ EFin

/-! # FC6: soundness of `U ≥ |∑ (attn2 − am) wT|` (hW) and of the E-part at one position (`fc5_point`) -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

theorem lpB_sound {P : ℕ} (S : Finset (Fin 63)) (hS : S.Nonempty) (a : Fin 63 → ℝ) (w lo hi : Fin 63 → ℤ)
    (ha : ∀ j ∈ S, (lo j : ℝ) / 2 ^ P ≤ a j ∧ a j ≤ (hi j : ℝ) / 2 ^ P) (hs : ∑ j ∈ S, a j = 1) :
    ∑ j ∈ S, a j * ((w j : ℝ) / 2 ^ P) ≤ (lpB P S hS w lo hi : ℝ) / 2 ^ P := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image fun k => lpUp (P := P) S w lo hi (w k)) (hS.image _))
  simp only [lpB]; rw [← hk]
  exact lpUp_sound S a w lo hi (w k) ha hs

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63)

theorem UtI_eq (t : Fin 8) : UtI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t =
    max (min (lpB P (kS i) (kS_ne i) (fun j => (wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t j).hi)
            (QQ P θ V sqd D c i).lo_ (QQ P θ V sqd D c i).hi_)
          (vtxUp (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Ah j).hi)
            (fun j => ((QQ P θ V sqd D c i).Al j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).hi)
            (fun j => (wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t j).hi)) -
        (dotI P ((FF P θ V sqd c).am i) (wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t)).lo +
        cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).dev j * werrI P θ (FF P θ V sqd c) (QQ P θ V sqd D c i) i t) (2 ^ P))
      (min (lpB P (kS i) (kS_ne i) (fun j => -(wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t j).lo)
            (QQ P θ V sqd D c i).lo_ (QQ P θ V sqd D c i).hi_)
          (vtxUp (kS i) (fun j => ((QQ P θ V sqd D c i).Ah j).lo) (fun j => ((QQ P θ V sqd D c i).Ah j).hi)
            (fun j => ((QQ P θ V sqd D c i).Al j).lo) (fun j => ((QQ P θ V sqd D c i).Al j).hi)
            (fun j => -(wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t j).lo)) +
        (dotI P ((FF P θ V sqd c).am i) (wvI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t)).hi +
        cdivI (∑ j ∈ kS i, (QQ P θ V sqd D c i).dev j * werrI P θ (FF P θ V sqd c) (QQ P θ V sqd D c i) i t) (2 ^ P)) := by
  simp only [UtI, memo1_id]

theorem CC_vh (j : Fin 63) (t : Fin 8) :
    (CC P θ V sqd D c).vh j t = (nhI P (FF P θ V sqd c) D.hFr D.vFr c j t).add (ofQ P (D.cr t)) := by
  simp [CC, mkCtx, memo2_id]

theorem QQ_sy64 : (QQ P θ V sqd D c i).sy64 = Iv.mul P ((FF P θ V sqd c).ly i).sg (natPt P 64) := by
  simp [QQ, mkPQ]

theorem QQ_sxl : (QQ P θ V sqd D c i).sxl = Iv.sub ((FF P θ V sqd c).ly i).sg (mulQ (ptI (QQ P θ V sqd D c i).nPD) (1 / 8)) := by
  simp only [QQ, mkPQ, memo1_id]

theorem QQ_ssum : (QQ P θ V sqd D c i).ssum = ((FF P θ V sqd c).ly i).sg.add (QQ P θ V sqd D c i).sxl := by
  simp only [QQ, mkPQ, memo1_id]

theorem QQ_rho2 : (QQ P θ V sqd D c i).rho2 =
    (Iv.mul P (divI P (Iv.mul P (ptI (QQ P θ V sqd D c i).Lab) (mulQ (ptI (QQ P θ V sqd D c i).nPD) (1 / 8)))
        (Iv.mul P (Iv.mul P ((FF P θ V sqd c).ly i).sg (QQ P θ V sqd D c i).ssum) (natPt P 64))) (natPt P 2)).add
      (divI P (Iv.mul P (ptI (QQ P θ V sqd D c i).nPD) (ptI (QQ P θ V sqd D c i).nPD)) (Iv.mul P (QQ P θ V sqd D c i).ssum (natPt P 64))) := by
  simp only [QQ, mkPQ, memo1_id]

end

section
variable {P : ℕ} (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (c : Fin 63 → Fin 8)
  (hsq : Real.sqrt (64 : ℕ) = sqd) (hA : atomsOK (mkAtoms P θ V sqd) = true)
  (hF : fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) = true)
  (D : EIn) (hD : EHyp P θ V D)
include hsq hA hF hD

theorem mem_vh (j : Fin 63) (t : Fin 8) :
    Iv.mem P (∑ e, rT θ t e * cent (Vj θ c j) e) ((CC P θ V sqd D c).vh j t) := by
  rw [CC_vh]
  have h := dir_Vj θ (rT θ t) c j
  simp only [dotProduct] at h
  rw [h]
  have e : ∑ e, nJ θ c j e * frv θ (rT θ t) e = cdot (nJ θ c j) D.Fr t := by
    simp only [cdot, hD.fFr]
  rw [e, ← hD.fcr t]
  exact iv_mem_add (mem_nh θ V sqd c hsq hA hF D.Fr D.hFr D.vFr hD.tFr j t) (mem_ofQ _)

theorem mem_sy64 (i : Fin 63) : Iv.mem P (sig lnEps (θ.hM2 V c i) * 64) (QQ P θ V sqd D c i).sy64 := by
  rw [QQ_sy64]
  have := iv_mem_mul (mem_sy θ V sqd c hsq hA hF i) (mem_natPt (P := P) 64); push_cast at this; exact this

/-- **hW.** -/
theorem hW_QQ (i : Fin 63) (hok : posOK P θ D (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) c i = true) (t : Fin 8) :
    |∑ j, dA θ V c i j * wT θ V c i t j| ≤ (UtI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨hR, -, h64, -, -, -, -, hvt⟩ := posOK_parts hok
  obtain ⟨hv1, hv2⟩ := hvt t
  set Q := QQ P θ V sqd D c i
  set F := FF P θ V sqd c
  set C := CC P θ V sqd D c
  set sy := sig lnEps (θ.hM2 V c i)
  set m := mT θ V c i t
  have hsy : 0 < sy := sig_pos _
  obtain ⟨K, hK⟩ := gJ_split θ V (PVm D) (rMat D.qV) c i (phibR θ V D c i)
  set g : Fin 63 → ℝ := fun j => YR θ V D c i ⬝ᵥ fun r => phiR θ D c j r - phibR θ V D c i r
  set er : Fin 63 → ℝ := fun j => cent (θ.hM2 V c i) ⬝ᵥ ((MVm θ - PVm D * (rMat D.qV)ᵀ)ᵀ *ᵥ nJ θ c j)
  set wt : Fin 63 → ℝ := fun j => ∑ e, rT θ t e * cent (Vj θ c j) e - m * (g j / (sy * 64))
  set ee : Fin 63 → ℝ := fun j => -(m / (sy * 64)) * er j
  have hz : ∀ j, ¬ j ≤ i → dA θ V c i j = 0 := fun j h => by
    simp only [dA, L3W.attn2, csm_zero _ _ _ h, sub_zero]
  have h0 : ∑ j ∈ kS i, dA θ V c i j = 0 := by
    simp only [dA, Finset.sum_sub_distrib, L3W.attn2, csm_sum_kS, sub_self]
  have e1 : ∑ j, dA θ V c i j * wT θ V c i t j = ∑ j ∈ kS i, (θ.attn2 c i j - csm (θ.sM2 V c) i j) * (wt j + ee j) := by
    rw [sum_kS _ i fun j h => by rw [hz j h, zero_mul]]
    have : ∑ j ∈ kS i, dA θ V c i j * wT θ V c i t j =
        ∑ j ∈ kS i, dA θ V c i j * (wt j + ee j) + (∑ j ∈ kS i, dA θ V c i j) * (-(m * K / (64 * sy))) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [wT, hK j, wt, ee, g, er, YR, phiR, m, sy]; push_cast
      field_simp; ring
    rw [this, h0, zero_mul, add_zero]; rfl
  rw [e1]
  have hjS : ∀ j ∈ kS i, j ≤ i := fun j hj => (Finset.mem_filter.1 hj).2
  have hamS : ∀ (w : Fin 63 → ℝ), ∑ j, csm (θ.sM2 V c) i j * w j = ∑ j ∈ kS i, csm (θ.sM2 V c) i j * w j := fun w =>
    sum_kS _ i fun j h => by rw [csm_zero _ _ _ h, zero_mul]
  have hwv : ∀ j, Iv.mem P (wt j) (wvI P θ F C Q i t j) := fun j => by
    have hg := mem_divI (mem_gj θ V sqd c hsq hA hF D hD i j) (mem_sy64 θ V sqd c hsq hA hF D hD i) h64
    exact iv_mem_sub (mem_vh θ V sqd c hsq hA hF D hD j t) (iv_mem_mul (mem_m θ V sqd c hsq hA hF i t) hg)
  have hee : ∀ j ∈ kS i, |ee j| ≤ (werrI P θ F Q i t : ℝ) / 2 ^ P := fun j _ => by
    have hq := mem_absI (mem_divI (mem_m θ V sqd c hsq hA hF i t) (mem_sy64 θ V sqd c hsq hA hF D hD i) h64)
    have he := gerr_QQ θ V sqd c hsq hA hF D hD i j
    simp only [ee, abs_mul, abs_neg]
    refine le_trans (mul_le_mul hq.2 he (abs_nonneg _) (le_trans (abs_nonneg _) hq.2)) ?_
    have := cdiv_ge (P := P) ((absI (divI P (mI θ (fwd P θ (mkAtoms P θ V sqd) sqd c) i t) Q.sy64)).hi * Q.gerr)
    simp only [werrI]; push_cast at this ⊢
    refine le_trans (le_of_eq ?_) this; ring
  have hbase : Iv.mem P (∑ j ∈ kS i, csm (θ.sM2 V c) i j * wt j) (dotI P (F.am i) (wvI P θ F C Q i t)) := by
    rw [← hamS]; exact mem_dotI _ _ _ _ (mem_am θ V sqd c hsq hA hF i) hwv
  have hbox : ∀ j ∈ kS i, (Q.lo_ j : ℝ) / 2 ^ P ≤ θ.attn2 c i j ∧ θ.attn2 c i j ≤ (Q.hi_ j : ℝ) / 2 ^ P := fun j hj =>
    attn_QQ θ V sqd c hsq hA hF D hD i hR j (hjS j hj)
  have hs1 : ∑ j ∈ kS i, θ.attn2 c i j = 1 := csm_sum_kS _ i
  have hUu : ∑ j ∈ kS i, θ.attn2 c i j * wt j ≤
      ((min (lpB P (kS i) (kS_ne i) (fun j => (wvI P θ F C Q i t j).hi) Q.lo_ Q.hi_)
        (vtxUp (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Ah j).hi) (fun j => (Q.Al j).lo) (fun j => (Q.Al j).hi)
          (fun j => (wvI P θ F C Q i t j).hi)) : ℤ) : ℝ) / 2 ^ P := by
    have hle : ∑ j ∈ kS i, θ.attn2 c i j * wt j ≤ ∑ j ∈ kS i, θ.attn2 c i j * (((wvI P θ F C Q i t j).hi : ℝ) / 2 ^ P) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwv j).2 (csm_nonneg _ _ _)
    push_cast; rw [← min_div_div_right hp.le]
    exact le_min (le_trans hle (lpB_sound _ _ _ _ _ _ hbox hs1)) (le_trans hle (vtx_QQ θ V sqd c hsq hA hF D hD i hR _ hv1))
  have hUd : ∑ j ∈ kS i, θ.attn2 c i j * -wt j ≤
      ((min (lpB P (kS i) (kS_ne i) (fun j => -(wvI P θ F C Q i t j).lo) Q.lo_ Q.hi_)
        (vtxUp (kS i) (fun j => (Q.Ah j).lo) (fun j => (Q.Ah j).hi) (fun j => (Q.Al j).lo) (fun j => (Q.Al j).hi)
          (fun j => -(wvI P θ F C Q i t j).lo)) : ℤ) : ℝ) / 2 ^ P := by
    have hle : ∑ j ∈ kS i, θ.attn2 c i j * -wt j ≤ ∑ j ∈ kS i, θ.attn2 c i j * (((-(wvI P θ F C Q i t j).lo : ℤ) : ℝ) / 2 ^ P) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by push_cast; rw [neg_div]; exact neg_le_neg (hwv j).1) (csm_nonneg _ _ _)
    push_cast; rw [← min_div_div_right hp.le]
    exact le_min (le_trans hle (lpB_sound _ _ _ _ _ _ hbox hs1)) (le_trans hle (vtx_QQ θ V sqd c hsq hA hF D hD i hR _ hv2))
  have hlt := lin_two (kS i) (θ.attn2 c i) (csm (θ.sM2 V c) i) wt ee (fun j => (Q.dev j : ℝ) / 2 ^ P)
    (fun _ => (werrI P θ F Q i t : ℝ) / 2 ^ P) _ _ _ _ hUu hbase.1 hUd
    (show -(((dotI P (F.am i) (wvI P θ F C Q i t)).hi : ℝ) / 2 ^ P) ≤ ∑ j ∈ kS i, csm (θ.sM2 V c) i j * -wt j by
      rw [show ∑ j ∈ kS i, csm (θ.sM2 V c) i j * -wt j = -∑ j ∈ kS i, csm (θ.sM2 V c) i j * wt j by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
      exact neg_le_neg hbase.2)
    (fun j hj => dA_abs θ V sqd c hsq hA hF D hD i hR j (hjS j hj)) hee
  refine le_trans hlt ?_
  have hd := dev_err_le (P := P) (kS i) Q.dev (werrI P θ F Q i t)
  rw [UtI_eq]; push_cast
  rw [← max_div_div_right hp.le, add_div, add_div, sub_div, add_div]
  apply max_le_max
  · push_cast at hd hUu ⊢; linarith
  · push_cast at hd hUd ⊢; linarith

/-- **the E-part at one position.** -/
theorem Epart_sound (i : Fin 63) (hok : posOK P θ D (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) c i = true)
    (t : Fin 8) :
    |cgap (θ.netLogits c i) (θ.mech2Logits V c i) t| ≤
      (GtI P θ (FF P θ V sqd c) (CC P θ V sqd D c) (QQ P θ V sqd D c i) i t : ℝ) / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨hR, hsx, h64, hd1, hd2, -, -, -⟩ := posOK_parts hok
  set Q := QQ P θ V sqd D c i
  set sy := sig lnEps (θ.hM2 V c i)
  set U := ((UtI P θ (FF P θ V sqd c) (CC P θ V sqd D c) Q i t : ℤ) : ℝ) / 2 ^ P
  set L := (Q.Lab : ℝ) / 2 ^ P
  set N := (Q.nPD : ℝ) / 2 ^ P
  have hsy : 0 < sy := sig_pos _
  have hsyI := mem_sy θ V sqd c hsq hA hF i
  have hds : Iv.mem P (N * (1 / 8 : ℚ)) (mulQ (ptI Q.nPD) (1 / 8)) := mem_mulQ (mem_ptI _) _
  have hsxI : Iv.mem P (sy - N * (1 / 8 : ℚ)) Q.sxl := by rw [QQ_sxl]; exact iv_mem_sub hsyI hds
  have e8 : N / Real.sqrt ((64 : ℕ) : ℝ) = N * (1 / 8 : ℚ) := by rw [sqrt64]; push_cast; ring
  have hsxpos : 0 < sy - N * (1 / 8 : ℚ) := lt_of_lt_of_le (div_pos (by exact_mod_cast hsx) hp) hsxI.1
  have hsl : 0 < sy - N / Real.sqrt ((64 : ℕ) : ℝ) := by rw [e8]; exact hsxpos
  have h := fc5_point θ V (by norm_num) c i t U L N |mT θ V c i t| sy
    (hW_QQ θ V sqd c hsq hA hF D hD i hok t) (hL_QQ θ V sqd c hsq hA hF D hD i hok)
    (hD_QQ θ V sqd c hsq hA hF D hD i hR) le_rfl hsy le_rfl hsl
  refine le_trans h ?_
  -- the bound is the value of the interval expression `GtI`
  set sx := sy - N * (1 / 8 : ℚ)
  have hss : Iv.mem P (sy + sx) Q.ssum := by rw [QQ_ssum]; exact iv_mem_add hsyI hsxI
  have hr1 := iv_mem_mul (mem_divI (iv_mem_mul (mem_ptI (P := P) Q.Lab) hds)
    (iv_mem_mul (iv_mem_mul hsyI hss) (mem_natPt (P := P) 64)) hd1) (mem_natPt (P := P) 2)
  have hr2 := mem_divI (iv_mem_mul (mem_ptI (P := P) Q.nPD) (mem_ptI (P := P) Q.nPD))
    (iv_mem_mul hss (mem_natPt (P := P) 64)) hd2
  have hrho : Iv.mem P ((L * (N * (1 / 8 : ℚ))) / (sy * (sy + sx) * (64 : ℕ)) * (2 : ℕ) + N * N / ((sy + sx) * (64 : ℕ)))
      Q.rho2 := by rw [QQ_rho2]; exact iv_mem_add hr1 hr2
  have hG := mem_divI (iv_mem_add (mem_ptI (P := P) (UtI P θ (FF P θ V sqd c) (CC P θ V sqd D c) Q i t))
    (iv_mem_mul (mem_absI (mem_m θ V sqd c hsq hA hF i t)) hrho)) hsxI hsx
  refine le_trans (le_of_eq ?_) hG.2
  rw [e8]
  have hsxne : sx ≠ 0 := hsxpos.ne'
  have hsyne : sy ≠ 0 := hsy.ne'
  have hsum : sy + sx ≠ 0 := by positivity
  push_cast
  ring

end

end FiveAxioms.FC.Ev

-- ================================================================ EDef

/-! # FC6: the evaluator `E_s` of FC-DEF-E and its soundness (`FC5Stmt`)

`E_s c i = min (G(c, i), B)` where `G` is the E-part (`Epos`, scale `2^-P`) when every positivity flag holds, and
`B = 16 · max_t ∑_e |r_t,e|` is the weights-only fallback: `cgap = ∑_e r_t,e (ln0(h2)_e − ln0(hM2)_e)` and `|ln0(·)_e| ≤ 8`. -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- weights-only fallback bound. -/
def Bfb (θ : L3W 8 63 64) : ℚ := 16 * (Finset.univ.image fun t : Fin 8 => ∑ e, |rTq θ t e|).max' (Finset.univ_nonempty.image _)

/-- **FC-DEF-E evaluator.** -/
noncomputable def Es (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn) (c : Fin 63 → Fin 8) (i : Fin 63) : ℚ :=
  if atomsOK (mkAtoms P θ V sqd) && fwdOK P (mkAtoms P θ V sqd) sqd c (fwd P θ (mkAtoms P θ V sqd) sqd c) then
    match Epos P θ D (fwd P θ (mkAtoms P θ V sqd) sqd c) (mkCtx P D (fwd P θ (mkAtoms P θ V sqd) sqd c) c) c i with
    | some v => min ((v : ℚ) / 2 ^ P) (Bfb θ)
    | none => Bfb θ
  else Bfb θ

theorem ln0_abs_le (x : Fin 64 → ℝ) (e : Fin 64) : |ln0 lnEps x e| ≤ 8 := by
  have h := ln0_nrm_le x (by norm_num); rw [sqrt64] at h
  refine le_trans ?_ h
  simp only [X.nrm]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun e => ln0 lnEps x e ^ 2) (fun e _ => sq_nonneg _) (Finset.mem_univ e))

theorem fallback (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (c : Fin 63 → Fin 8) (i : Fin 63) (t : Fin 8) :
    |cgap (θ.netLogits c i) (θ.mech2Logits V c i) t| ≤ (Bfb θ : ℝ) := by
  simp only [L3W.netLogits, L3W.mech2Logits]
  rw [cgap_readout]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hrt : ∀ e, ((θ.gf e : ℝ) * ((θ.U e t : ℝ) - (∑ z, (θ.U e z : ℝ)) / ((8 : ℕ) : ℝ))) = (rTq θ t e : ℝ) := fun e => by
    simp only [rTq]; push_cast; ring
  calc ∑ e, |(θ.gf e : ℝ) * ((θ.U e t : ℝ) - (∑ z, (θ.U e z : ℝ)) / ((8 : ℕ) : ℝ)) *
          (ln0 lnEps (θ.h2 c i) e - ln0 lnEps (θ.hM2 V c i) e)|
      ≤ ∑ e, |(rTq θ t e : ℝ)| * 16 := Finset.sum_le_sum fun e _ => by
        rw [hrt, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine le_trans (abs_sub _ _) ?_
        linarith [ln0_abs_le (θ.h2 c i) e, ln0_abs_le (θ.hM2 V c i) e]
    _ = 16 * ((∑ e, |rTq θ t e| : ℚ) : ℝ) := by push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ (Bfb θ : ℝ) := by
        have hm : (∑ e, |rTq θ t e| : ℚ) ≤ (Finset.univ.image fun t : Fin 8 => ∑ e, |rTq θ t e|).max' (Finset.univ_nonempty.image _) :=
          Finset.le_max' _ _ (Finset.mem_image_of_mem (fun t : Fin 8 => ∑ e, |rTq θ t e|) (Finset.mem_univ t))
        have hm' : ((∑ e, |rTq θ t e| : ℚ) : ℝ) ≤ (((Finset.univ.image fun t : Fin 8 => ∑ e, |rTq θ t e|).max' (Finset.univ_nonempty.image _) : ℚ) : ℝ) := by
          exact_mod_cast hm
        simp only [Bfb]; push_cast at hm' ⊢
        exact mul_le_mul_of_nonneg_left hm' (by norm_num)

/-- **FC-DEF-E soundness** (every context, every position). -/
theorem Es_sound (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn)
    (hsq : Real.sqrt (64 : ℕ) = sqd) (hD : EHyp P θ V D) (c : Fin 63 → Fin 8) (i : Fin 63) (t : Fin 8) :
    |cgap (θ.netLogits c i) (θ.mech2Logits V c i) t| ≤ (Es P θ V sqd D c i : ℝ) := by
  have hfb := fallback θ V c i t
  unfold Es
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hA, hF⟩ := h
    split
    · next v hv =>
      simp only [Epos] at hv
      split_ifs at hv with hok
      · simp only [Option.some.injEq] at hv
        have hE := Epart_sound θ V sqd c hsq hA hF D hD i hok t
        push_cast
        refine le_min ?_ hfb
        rw [← hv]
        refine le_trans hE (div_le_div_of_nonneg_right ?_ (by positivity))
        exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    · exact hfb
  · exact hfb

/-- the FC-T5 statement shape for `E_s`. -/
theorem Es_FC5 (P : ℕ) (θ : L3W 8 63 64) (V : Fin 64 → Fin 16 → ℚ) (sqd : ℚ) (D : EIn)
    (hsq : Real.sqrt (64 : ℕ) = sqd) (hD : EHyp P θ V D) (imax : ℕ) : FC5Stmt θ V (Es P θ V sqd D) imax :=
  fun c i _ _ y => Es_sound P θ V sqd D hsq hD c i y

/-- FC-T3a from FC-T5: a margin `> 2E` over M′₂'s logits gives the network the same strict argmax. -/
theorem margin_of_bound {K T d r : ℕ} (θ : L3W K T d) (V : Fin d → Fin r → ℚ) (E : (Fin T → Fin K) → Fin T → ℚ) (imax : ℕ)
    (h : FC5Stmt θ V E imax) : FC5MarginStmt θ V E imax := by
  intro c i y h1 h2 hm z hz
  have hy := abs_le.1 (h c i h1 h2 y)
  have hzz := abs_le.1 (h c i h1 h2 z)
  have := hm z hz
  simp only [cgap] at hy hzz
  linarith [hy.1, hy.2, hzz.1, hzz.2]

end FiveAxioms.FC.Ev

-- ================================================================ EInst

/-! # FC6: generic adapters from certified tables to the hypotheses `EHyp` of `E_s` -/

open Finset Matrix

namespace FiveAxioms.FC.Ev

open FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.ProvedX FiveAxioms.FC

/-- the interval `[c − r, c + r]`, rounded outward to scale `2^-P`. -/
def ivR (P : ℕ) (c r : ℚ) : Iv := ⟨⌊(c - r) * 2 ^ P⌋, ⌈(c + r) * 2 ^ P⌉⟩
/-- the upper end `c + r`, rounded up to scale `2^-P`. -/
def upR (P : ℕ) (c r : ℚ) : ℤ := ⌈(c + r) * 2 ^ P⌉

theorem le_upR {P : ℕ} {c r : ℚ} {y : ℝ} (h : y ≤ (c : ℝ) + r) : y ≤ (upR P c r : ℝ) / 2 ^ P := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ hP]
  have h3 : (((c + r) * 2 ^ P : ℚ) : ℝ) ≤ (((⌈(c + r) * 2 ^ P⌉ : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast Int.le_ceil ((c + r) * 2 ^ P)
  simp only [upR]; push_cast at h3 ⊢
  nlinarith

theorem mem_ivR {P : ℕ} {c r : ℚ} {y : ℝ} (h : |(c : ℝ) - y| ≤ r) : Iv.mem P y (ivR P c r) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · rw [div_le_iff₀ hP]
    have h3 : (((⌊(c - r) * 2 ^ P⌋ : ℤ) : ℚ) : ℝ) ≤ (((c - r) * 2 ^ P : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le ((c - r) * 2 ^ P)
    simp only [ivR]; push_cast at h3 ⊢
    nlinarith
  · exact le_upR (by linarith)

theorem coltabs_of {P m : ℕ} (θ : L3W 8 63 64) (col : Fin 64 → Fin m → ℚ) (hc vc : Fin 8 → Fin 63 → Fin m → ℚ) (rh rv : ℚ)
    (hh : ∀ x j r, |(hc x j r : ℝ) - cdot (cent (θ.toL2W.e0 x j)) col r| ≤ rh)
    (hv : ∀ x j r, |(vc x j r : ℝ) - cdot (cent (θ.toL2W.v1 x j)) col r| ≤ rv) :
    ColTabs P θ col (fun x j r => ivR P (hc x j r) rh) (fun x j r => ivR P (vc x j r) rv) :=
  ⟨fun x j r => mem_ivR (hh x j r), fun x j r => mem_ivR (hv x j r)⟩

/-- a column of a column-major list matrix, as a rational matrix. -/
noncomputable def qcol {m : ℕ} (L : List (List ℤ)) (s : ℕ) : Fin 64 → Fin m → ℚ := fun e r => ((L.getD r.val []).getD e.val 0 : ℚ) / 2 ^ s

theorem cdot_qcol {m : ℕ} (x : Fin 64 → ℝ) (L : List (List ℤ)) (s : ℕ) (r : Fin m) :
    cdot x (qcol L s) r = ∑ e : Fin 64, x e * colR L s r.val e := by
  simp only [cdot, qcol, colR]; push_cast; rfl

theorem rMat_qcol {m : ℕ} {L : List (List ℤ)} (h : shp m 64 L) (s : ℕ) : rMat (qcol L s) = toM 64 m (trL 64 L) s := by
  ext e r; simp only [rMat, qcol, toM]; rw [trL_get h]; push_cast; rfl

theorem tab_close {c y : ℝ} {cq : ℚ} {R : ℚ} (hc : (cq : ℝ) = c) (h : |c - y| ≤ R) : |(cq : ℝ) - y| ≤ R := hc ▸ h

/-- Gram-bound adapter (`A₀`). -/
theorem gA_of (θ : L3W 8 63 64) (D : EIn) (M : Matrix (Fin 64) (Fin 64) ℝ) (c : ℝ)
    (hM : ∀ e e', M e e' = A0m θ.toL2W e e' - ∑ r, (D.al e r : ℝ) * (D.sA r : ℝ) * (D.be e' r : ℝ))
    (hg : ∀ v : Fin 64 → ℝ, X.nrm (fun k => ∑ j, M k j * v j) ≤ c * X.nrm v) (hc : c ≤ D.cA) (w : Fin 64 → ℝ) :
    X.nrm (fun e => ∑ e', (A0m θ.toL2W e e' - ∑ r, (D.al e r : ℝ) * (D.sA r : ℝ) * (D.be e' r : ℝ)) * w e') ≤
      (D.cA : ℝ) * X.nrm w := by
  simp_rw [← hM]
  exact le_trans (hg w) (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

/-- Gram-bound adapter (matrix–vector form). -/
theorem gmv_of {m : ℕ} (A M : Matrix (Fin 64) (Fin m) ℝ) (c C : ℝ) (hAM : A = M)
    (hg : ∀ v : Fin m → ℝ, X.nrm (fun k => ∑ j, M k j * v j) ≤ c * X.nrm v) (hc : c ≤ C) (w : Fin m → ℝ) :
    X.nrm (A *ᵥ w) ≤ C * X.nrm w := by
  subst hAM
  exact le_trans (hg w) (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

theorem ABt_apply (A B : Matrix (Fin 64) (Fin 16) ℝ) (d : Fin 16 → ℝ) (e e' : Fin 64) :
    (A * Matrix.diagonal d * Bᵀ) e e' = ∑ r, A e r * d r * B e' r := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- frame identity for `frv` from a rational image of `cent ρ`. -/
theorem frv_eq (θ : L3W 8 63 64) (ρ : Fin 64 → ℝ) (z : Fin 64 → ℚ) (hz : ∀ e, cent ρ e = (z e : ℝ)) (e : Fin 64) :
    frv θ ρ e = ((θ.g2 e * ∑ f, θ.Wv2 e f * ∑ g, θ.Wo2 f g * z g : ℚ) : ℝ) := by
  unfold frv; rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, qM, hz]; push_cast; ring_nf

theorem crv_eq (θ : L3W 8 63 64) (ρ : Fin 64 → ℝ) (z : Fin 64 → ℚ) (hz : ∀ e, cent ρ e = (z e : ℝ)) :
    crv θ ρ = ((∑ e, θ.b2 e * ∑ f, θ.Wv2 e f * ∑ g, θ.Wo2 f g * z g : ℚ) : ℝ) := by
  unfold crv; rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, qM, hz]; push_cast; ring_nf

/-- `√orth ≤ orth` for `orth ≥ 1`. -/
theorem sqrt_le_self' {o : ℝ} (h : 1 ≤ o) : Real.sqrt o ≤ o := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- a packed table centre, as a rational. -/
def tQ (WB : ℕ) (OFF : ℤ) (np : ℕ) (P : List ℕ) (SB n k : ℕ) : ℚ := ((unpk WB OFF np (P.getD n 0)).getD k 0 : ℚ) / 2 ^ SB

theorem tQ_eq (WB : ℕ) (OFF : ℤ) (np : ℕ) (P : List ℕ) (SB n k : ℕ) :
    (tQ WB OFF np P SB n k : ℝ) = tabR WB OFF np P SB n k := by
  simp only [tQ, tabR]; push_cast; rfl

theorem le_add_of_abs {c r : ℚ} {y : ℝ} (h : |(c : ℝ) - y| ≤ r) : y ≤ (c : ℝ) + r := by
  linarith [(abs_le.1 h).1]

theorem le_upR' {P : ℕ} {c r : ℚ} {y : ℝ} (h : |(c : ℝ) - y| ≤ r) : y ≤ (upR P c r : ℝ) / 2 ^ P := le_upR (le_add_of_abs h)

end FiveAxioms.FC.Ev
