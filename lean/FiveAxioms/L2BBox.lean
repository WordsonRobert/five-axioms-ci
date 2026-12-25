import FiveAxioms.L2BKron
import FiveAxioms.Explain

/-! Soundness of the L2-B box arithmetic (`L2BCheck`). A box `b` contains `x : Fin 64 → ℝ` when every coordinate is within `b.r / 2^P`
of `b.c[e] / 2^P`. -/

open Finset

namespace FiveAxioms.X.L2B

attribute [local irreducible] P

/-- Box membership. -/
def BMem (b : Bx) (x : Fin 64 → ℝ) : Prop := ∀ e : Fin 64, |x e - (b.c.getD e 0 : ℝ) / 2 ^ P| ≤ (b.r : ℝ) / 2 ^ P

theorem labs_eq (l : List ℤ) : labs l = ∑ e ∈ range l.length, |l.getD e 0| := by
  have h : ∀ (acc : ℤ) (l : List ℤ), l.foldl (fun s x => s + |x|) acc = acc + ∑ e ∈ range l.length, |l.getD e 0| := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]; ring
  rw [labs, h, zero_add]

theorem foldl_max_ge (l : List ℤ) (acc : ℤ) : acc ≤ l.foldl max acc ∧ ∀ v ∈ l, v ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max acc c)
    refine ⟨(le_max_left _ _).trans h1, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (le_max_right _ _).trans h1
    · exact h2 v hv

theorem le_lmax (l : List ℤ) (v : ℤ) (hv : v ∈ l) : v ≤ lmax l := (foldl_max_ge l 0).2 v hv
theorem lmax_nonneg (l : List ℤ) : 0 ≤ lmax l := (foldl_max_ge l 0).1

theorem getD_mem_of_lt (l : List ℤ) (e : ℕ) (h : e < l.length) : l.getD e 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem _

theorem two_pow_P_pos : (0 : ℝ) < 2 ^ P := by positivity

/-- Sum over `Fin 64` as a sum over `range 64`. -/
theorem sum_fin_range (f : ℕ → ℝ) : ∑ e : Fin 64, f e = ∑ e ∈ range 64, f e := Fin.sum_univ_eq_sum_range f 64

/-- Box dot product. -/
theorem bdot_sound (bx by_ : Bx) (hx : bx.ok = true) (hy : by_.ok = true) (x y : Fin 64 → ℝ) (mx : BMem bx x) (my : BMem by_ y) :
    Iv.mem P (∑ e, x e * y e) (bdot bx.pF by_.pR) := by
  simp only [Bx.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hx hy
  obtain ⟨⟨hxl, hxb⟩, hxr⟩ := hx
  obtain ⟨⟨hyl, hyb⟩, hyr⟩ := hy
  have hD := kdot_eq bx.c by_.c hxl hyl hxb hyb
  simp only [bdot, Bx.pF, Bx.pR]
  rw [hD, labs_eq, labs_eq, hxl, hyl]
  set q : ℝ := 2 ^ P with hq
  have hq0 : 0 < q := two_pow_P_pos
  -- per-coordinate error
  set c : ℕ → ℝ := fun e => (bx.c.getD e 0 : ℝ)
  set d : ℕ → ℝ := fun e => (by_.c.getD e 0 : ℝ)
  have hrx : (0 : ℝ) ≤ bx.r := by exact_mod_cast hxr
  have hry : (0 : ℝ) ≤ by_.r := by exact_mod_cast hyr
  have herr : ∀ e : Fin 64, |x e * y e - c e * d e / q ^ 2| ≤ (bx.r * |d e| + |c e| * by_.r + bx.r * by_.r) / q ^ 2 := by
    intro e
    have h1 := mx e; have h2 := my e
    set δ := x e - c e / q; set η := y e - d e / q
    have hδ : |δ| ≤ bx.r / q := h1
    have hη : |η| ≤ by_.r / q := h2
    have hxy : x e * y e - c e * d e / q ^ 2 = δ * (d e / q) + (c e / q) * η + δ * η := by
      simp only [δ, η]; field_simp; ring
    rw [hxy]
    calc |δ * (d e / q) + (c e / q) * η + δ * η| ≤ |δ| * (|d e| / q) + (|c e| / q) * |η| + |δ| * |η| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_div, abs_of_pos hq0]
          · rw [abs_mul, abs_div, abs_of_pos hq0]
          · rw [abs_mul]
      _ ≤ (bx.r / q) * (|d e| / q) + (|c e| / q) * (by_.r / q) + (bx.r / q) * (by_.r / q) := by
          gcongr
      _ = _ := by field_simp
  have hsum : |∑ e : Fin 64, x e * y e - (∑ e ∈ range 64, c e * d e) / q ^ 2| ≤
      (bx.r * ∑ e ∈ range 64, |d e| + (∑ e ∈ range 64, |c e|) * by_.r + 64 * bx.r * by_.r) / q ^ 2 := by
    rw [Finset.sum_div, ← sum_fin_range (fun e => c e * d e / q ^ 2), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => herr e).trans (le_of_eq ?_)
    rw [← Finset.sum_div, div_left_inj₀ (by positivity)]
    rw [sum_fin_range (fun e => bx.r * |d e| + |c e| * by_.r + bx.r * by_.r), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul]; push_cast; ring
  have cast_c : ((∑ e ∈ range 64, bx.c.getD e 0 * by_.c.getD e 0 : ℤ) : ℝ) = ∑ e ∈ range 64, c e * d e := by push_cast; rfl
  have cast_ac : ((∑ e ∈ range 64, |bx.c.getD e 0| : ℤ) : ℝ) = ∑ e ∈ range 64, |c e| := by push_cast; rfl
  have cast_ad : ((∑ e ∈ range 64, |by_.c.getD e 0| : ℤ) : ℝ) = ∑ e ∈ range 64, |d e| := by push_cast; rfl
  have habs := abs_le.1 hsum
  set R : ℝ := bx.r * ∑ e ∈ range 64, |d e| + (∑ e ∈ range 64, |c e|) * by_.r + 64 * bx.r * by_.r
  set Dz : ℤ := ∑ e ∈ range 64, bx.c.getD e 0 * by_.c.getD e 0
  set Rz : ℤ := bx.r * ∑ e ∈ range 64, |by_.c.getD e 0| + (∑ e ∈ range 64, |bx.c.getD e 0|) * by_.r + 64 * bx.r * by_.r
  have hRz : (Rz : ℝ) = R := by simp only [Rz, R]; push_cast; rfl
  have hDz : (Dz : ℝ) = ∑ e ∈ range 64, c e * d e := cast_c
  constructor
  · calc _ ≤ ((Dz - Rz : ℤ) : ℝ) / q / q := div_le_div_of_nonneg_right (ProvedX.fdivP_le P _) hq0.le
      _ = (∑ e ∈ range 64, c e * d e) / q ^ 2 - R / q ^ 2 := by push_cast; rw [hRz, hDz]; ring
      _ ≤ _ := by linarith [habs.1]
  · calc _ ≤ (∑ e ∈ range 64, c e * d e) / q ^ 2 + R / q ^ 2 := by linarith [habs.2]
      _ = ((Dz + Rz : ℤ) : ℝ) / q / q := by push_cast; rw [hRz, hDz]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (ProvedX.le_cdivP P _) hq0.le

theorem BMem.r_nonneg {b : Bx} {x : Fin 64 → ℝ} (h : BMem b x) : (0 : ℝ) ≤ b.r := by
  have := (abs_nonneg _).trans (h 0)
  exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 two_pow_P_pos))

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) (e : ℕ) (d : α) (d' : β) (h : e < l.length) :
    (l.map f).getD e d' = f (l.getD e d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

theorem getD_zipWith_lt {α β γ : Type*} (l : List α) (l' : List β) (f : α → β → γ) (e : ℕ) (d : α) (d' : β) (d'' : γ)
    (h : e < l.length) (h' : e < l'.length) : (List.zipWith f l l').getD e d'' = f (l.getD e d) (l'.getD e d') := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']; rfl

theorem getD_mem_lt {α : Type*} (l : List α) (e : ℕ) (d : α) (h : e < l.length) : l.getD e d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem _

theorem ivBox_sound (l : List Iv) (hl : l.length = 64) (x : Fin 64 → ℝ) (h : ∀ e : Fin 64, Iv.mem P (x e) (l.getD e ⟨0, 0⟩)) :
    BMem (ivBox l) x := by
  intro e
  have he : (e : ℕ) < l.length := by rw [hl]; exact e.isLt
  set I := l.getD e ⟨0, 0⟩
  have hc : (ivBox l).c.getD e 0 = (I.lo + I.hi) / 2 := by simp only [ivBox]; try rw [getD_map_lt _ _ _ ⟨0, 0⟩ _ he]
  have hlen : (l.map fun I : Iv => (I.lo + I.hi) / 2).length = 64 := by rw [List.length_map, hl]
  have hr : max (I.hi - (I.lo + I.hi) / 2) ((I.lo + I.hi) / 2 - I.lo) ≤ (ivBox l).r := by
    simp only [ivBox]
    refine le_lmax _ _ ?_
    have := getD_mem_lt (List.zipWith (fun I c => max (I.hi - c) (c - I.lo)) l (l.map fun I : Iv => (I.lo + I.hi) / 2)) e 0
      (by rw [List.length_zipWith, hlen, hl]; omega)
    rwa [getD_zipWith_lt _ _ _ _ ⟨0, 0⟩ 0 _ he (by rw [hlen]; omega), getD_map_lt _ _ _ ⟨0, 0⟩ _ he] at this
  rw [hc]
  obtain ⟨h1, h2⟩ := h e
  have hq := two_pow_P_pos
  set c : ℤ := (I.lo + I.hi) / 2
  have a1 : ((I.hi - c : ℤ) : ℝ) ≤ (ivBox l).r := by exact_mod_cast (le_max_left _ _).trans hr
  have a2 : ((c - I.lo : ℤ) : ℝ) ≤ (ivBox l).r := by exact_mod_cast (le_max_right _ _).trans hr
  push_cast at a1 a2
  rw [abs_le]; constructor
  · have : (I.lo : ℝ) / 2 ^ P - c / 2 ^ P ≥ -((ivBox l).r / 2 ^ P) := by rw [← sub_div, ← neg_div]; gcongr; linarith
    linarith
  · have : (I.hi : ℝ) / 2 ^ P - c / 2 ^ P ≤ (ivBox l).r / 2 ^ P := by rw [← sub_div]; gcongr
    linarith

/-- Matrix–vector product with the columns of `M` given as reversed packed boxes. -/
theorem matvec_sound (b : Bx) (hb : b.ok = true) (x : Fin 64 → ℝ) (hx : BMem b x) (cols : List PB) (M : Fin 64 → Fin 64 → ℝ)
    (Bf : ℕ → Bx) (hl : cols.length = 64) (hc : ∀ f : Fin 64, cols.getD f ⟨0, 0, 0, 0⟩ = (Bf f).pR ∧ (Bf f).ok = true ∧
      BMem (Bf f) (fun e => M e f)) :
    BMem (matvec b cols) (fun f => ∑ e, x e * M e f) := by
  refine ivBox_sound _ (by rw [List.length_map, hl]) _ fun f => ?_
  have hf : (f : ℕ) < cols.length := by rw [hl]; exact f.isLt
  rw [getD_map_lt _ _ _ ⟨0, 0, 0, 0⟩ _ hf, (hc f).1]
  exact bdot_sound b (Bf f) hb (hc f).2.1 x _ hx (hc f).2.2

theorem sum_fin64_eq (l : List ℤ) (hl : l.length = 64) : ((lsum l : ℤ) : ℝ) = ∑ e : Fin 64, (l.getD e 0 : ℝ) := by
  rw [lsum_eq, hl, sum_fin_range (fun e => (l.getD e 0 : ℝ))]; push_cast; rfl

/-- Centring. -/
theorem cent_sound (b : Bx) (hl : b.c.length = 64) (x : Fin 64 → ℝ) (hx : BMem b x) : BMem (cent b) (X.cent x) := by
  intro e
  have he : (e : ℕ) < b.c.length := by rw [hl]; exact e.isLt
  simp only [cent]
  rw [getD_map_lt _ _ _ 0 _ he]
  have hq := two_pow_P_pos
  set m : ℤ := lsum b.c / 64
  have hm1 : (m : ℝ) * 64 ≤ lsum b.c := by exact_mod_cast Int.ediv_mul_le _ (by norm_num)
  have hm2 : (lsum b.c : ℝ) < (m + 1) * 64 := by
    have := Int.lt_ediv_add_one_mul_self (lsum b.c) (show (0 : ℤ) < 64 by norm_num); exact_mod_cast this
  rw [sum_fin64_eq _ hl] at hm1 hm2
  have hmean : |X.mean x - (∑ f : Fin 64, (b.c.getD f 0 : ℝ)) / 64 / 2 ^ P| ≤ b.r / 2 ^ P := by
    rw [X.mean, Nat.cast_ofNat, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f, |x f / 64 - (b.c.getD f 0 : ℝ) / 64 / 2 ^ P| = ∑ f, |x f - (b.c.getD f 0 : ℝ) / 2 ^ P| / 64 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [show x f / 64 - (b.c.getD f 0 : ℝ) / 64 / 2 ^ P = (x f - (b.c.getD f 0 : ℝ) / 2 ^ P) / 64 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      _ ≤ ∑ _f : Fin 64, ((b.r : ℝ) / 2 ^ P) / 64 := Finset.sum_le_sum fun f _ => div_le_div_of_nonneg_right (hx f) (by norm_num)
      _ = b.r / 2 ^ P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hxe := hx e
  rw [X.cent]
  push_cast
  rw [abs_le] at hmean hxe ⊢
  have hr := hx.r_nonneg
  set S := ∑ f : Fin 64, (b.c.getD f 0 : ℝ)
  have hν1 : ((m : ℝ) - S / 64) / 2 ^ P ≥ -1 / 2 ^ P := by gcongr; linarith
  have hν2 : ((m : ℝ) - S / 64) / 2 ^ P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
  have h1q : 0 < 1 / (2 : ℝ) ^ P := by positivity
  have e1 : ((2 : ℝ) * b.r + 1) / 2 ^ P = b.r / 2 ^ P + b.r / 2 ^ P + 1 / 2 ^ P := by ring
  have e2 : x e - X.mean x - ((b.c.getD e 0 : ℝ) - m) / 2 ^ P = (x e - (b.c.getD e 0 : ℝ) / 2 ^ P) - (X.mean x - S / 64 / 2 ^ P)
      + ((m : ℝ) - S / 64) / 2 ^ P := by ring
  rw [e1, e2, neg_div] at *
  constructor <;> linarith [hxe.1, hxe.2, hmean.1, hmean.2]

theorem add_sound (bx by_ : Bx) (hx : bx.c.length = 64) (hy : by_.c.length = 64) (x y : Fin 64 → ℝ) (mx : BMem bx x)
    (my : BMem by_ y) : BMem (add bx by_) (fun e => x e + y e) := by
  intro e
  have hex : (e : ℕ) < bx.c.length := by rw [hx]; exact e.isLt
  have hey : (e : ℕ) < by_.c.length := by rw [hy]; exact e.isLt
  simp only [add]
  rw [getD_zipWith_lt _ _ _ _ 0 0 _ hex hey]
  have h1 := abs_le.1 (mx e); have h2 := abs_le.1 (my e)
  push_cast
  rw [abs_le, add_div, add_div]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sub_sound (bx by_ : Bx) (hx : bx.c.length = 64) (hy : by_.c.length = 64) (x y : Fin 64 → ℝ) (mx : BMem bx x)
    (my : BMem by_ y) : BMem (sub bx by_) (fun e => x e - y e) := by
  intro e
  have hex : (e : ℕ) < bx.c.length := by rw [hx]; exact e.isLt
  have hey : (e : ℕ) < by_.c.length := by rw [hy]; exact e.isLt
  simp only [sub]
  rw [getD_zipWith_lt _ _ _ _ 0 0 _ hex hey]
  have h1 := abs_le.1 (mx e); have h2 := abs_le.1 (my e)
  push_cast
  rw [abs_le, sub_div, add_div]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem fdivP_gt (m : ℤ) : (m : ℝ) / 2 ^ P - 1 < ((fdivP P m : ℤ) : ℝ) := by
  have hq : (0 : ℤ) < 2 ^ P := by positivity
  have h := Int.lt_ediv_add_one_mul_self m hq
  have h' : (m : ℝ) < ((fdivP P m : ℤ) + 1) * 2 ^ P := by simp only [fdivP]; exact_mod_cast h
  have hq' : (0 : ℝ) < 2 ^ P := two_pow_P_pos
  rw [div_sub_one hq'.ne', div_lt_iff₀ hq']; linarith

/-- Elementwise product. -/
theorem emul_sound (bx by_ : Bx) (hx : bx.c.length = 64) (hy : by_.c.length = 64) (x y : Fin 64 → ℝ) (mx : BMem bx x)
    (my : BMem by_ y) : BMem (emul bx by_) (fun e => x e * y e) := by
  intro e
  have hex : (e : ℕ) < bx.c.length := by rw [hx]; exact e.isLt
  have hey : (e : ℕ) < by_.c.length := by rw [hy]; exact e.isLt
  set c := bx.c.getD e 0; set d := by_.c.getD e 0
  have hc : (emul bx by_).c.getD e 0 = fdivP P (c * d) := by simp only [emul]; rw [getD_zipWith_lt _ _ _ _ 0 0 _ hex hey]
  have hr : cdivP P (|c| * by_.r + bx.r * |d| + bx.r * by_.r) + 1 ≤ (emul bx by_).r := by
    simp only [emul]
    refine (add_le_add_iff_right 1).2 (le_lmax _ _ ?_)
    have := getD_mem_lt (List.zipWith (fun a b => cdivP P (|a| * by_.r + bx.r * |b| + bx.r * by_.r)) bx.c by_.c) e 0
      (by rw [List.length_zipWith, hx, hy]; exact lt_min e.isLt e.isLt)
    rwa [getD_zipWith_lt _ _ _ _ 0 0 _ hex hey] at this
  rw [hc]
  set q : ℝ := 2 ^ P
  have hq : 0 < q := two_pow_P_pos
  have hrx := mx.r_nonneg; have hry := my.r_nonneg
  set δ := x e - c / q; set η := y e - d / q
  have hδ : |δ| ≤ bx.r / q := mx e
  have hη : |η| ≤ by_.r / q := my e
  have hxy : x e * y e - (c * d : ℤ) / q / q = δ * (d / q) + (c / q) * η + δ * η := by
    simp only [δ, η]; push_cast; field_simp; ring
  have herr : |x e * y e - (c * d : ℤ) / q / q| ≤ ((|c| * by_.r + bx.r * |d| + bx.r * by_.r : ℤ) : ℝ) / q / q := by
    rw [hxy]
    calc |δ * (d / q) + (c / q) * η + δ * η| ≤ |δ| * (|(d : ℝ)| / q) + (|(c : ℝ)| / q) * |η| + |δ| * |η| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_div, abs_of_pos hq]
          · rw [abs_mul, abs_div, abs_of_pos hq]
          · rw [abs_mul]
      _ ≤ (bx.r / q) * (|(d : ℝ)| / q) + (|(c : ℝ)| / q) * (by_.r / q) + (bx.r / q) * (by_.r / q) := by gcongr
      _ = _ := by push_cast; field_simp; ring
  have hf1 := ProvedX.fdivP_le P (c * d)
  have hf2 := fdivP_gt (c * d)
  have hcd := ProvedX.le_cdivP P (|c| * by_.r + bx.r * |d| + bx.r * by_.r)
  have hr' : ((cdivP P (|c| * by_.r + bx.r * |d| + bx.r * by_.r) : ℤ) : ℝ) + 1 ≤ (emul bx by_).r := by exact_mod_cast hr
  rw [abs_le] at herr ⊢
  have k1 : ((|c| * by_.r + bx.r * |d| + bx.r * by_.r : ℤ) : ℝ) / q / q ≤ (((cdivP P _ : ℤ) : ℝ)) / q :=
    div_le_div_of_nonneg_right hcd hq.le
  have k2 : (((c * d : ℤ) : ℝ) / q - 1) / q < ((fdivP P (c * d) : ℤ) : ℝ) / q := div_lt_div_of_pos_right hf2 hq
  have k3 : ((fdivP P (c * d) : ℤ) : ℝ) / q ≤ ((c * d : ℤ) : ℝ) / q / q := div_le_div_of_nonneg_right hf1 hq.le
  have k4 : ((cdivP P (|c| * by_.r + bx.r * |d| + bx.r * by_.r) : ℤ) : ℝ) / q + 1 / q ≤ ((emul bx by_).r : ℝ) / q := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hr' hq.le
  have k5 : (((c * d : ℤ) : ℝ) / q - 1) / q = ((c * d : ℤ) : ℝ) / q / q - 1 / q := by ring
  constructor <;> linarith [herr.1, herr.2]

/-- A scalar interval as a constant box. -/
theorem scalBox_sound (I : Iv) (s : ℝ) (h : Iv.mem P s I) : BMem (scalBox I) (fun _ => s) := by
  intro e
  simp only [scalBox]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt e.isLt, Option.getD_some]
  obtain ⟨h1, h2⟩ := h
  set c := (I.lo + I.hi) / 2
  have a1 : ((I.hi - c : ℤ) : ℝ) ≤ max (I.hi - c) (c - I.lo) := by exact_mod_cast le_max_left _ _
  have a2 : ((c - I.lo : ℤ) : ℝ) ≤ max (I.hi - c) (c - I.lo) := by exact_mod_cast le_max_right _ _
  push_cast at a1 a2
  have hq := two_pow_P_pos
  rw [abs_le]; constructor
  · have : (I.lo : ℝ) / 2 ^ P - c / 2 ^ P ≥ -((max (I.hi - c) (c - I.lo) : ℤ) : ℝ) / 2 ^ P := by
      rw [← sub_div]; gcongr; push_cast; linarith
    rw [neg_div] at this; linarith
  · have : (I.hi : ℝ) / 2 ^ P - c / 2 ^ P ≤ ((max (I.hi - c) (c - I.lo) : ℤ) : ℝ) / 2 ^ P := by
      rw [← sub_div]; gcongr; push_cast; linarith
    linarith

/-- Division by a positive integer. -/
theorem divN_sound (b : Bx) (hl : b.c.length = 64) (N : ℤ) (hN : 0 < N) (x : Fin 64 → ℝ) (hx : BMem b x) :
    BMem (divN b N) (fun e => x e / N) := by
  intro e
  have he : (e : ℕ) < b.c.length := by rw [hl]; exact e.isLt
  simp only [divN]
  rw [getD_map_lt _ _ _ 0 _ he]
  set c := b.c.getD e 0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq := two_pow_P_pos
  have f1 : ((c / N : ℤ) : ℝ) ≤ c / N := by
    rw [le_div_iff₀ hNr]; exact_mod_cast Int.ediv_mul_le c hN.ne'
  have f2 : (c : ℝ) / N < (c / N : ℤ) + 1 := by
    rw [div_lt_iff₀ hNr]; exact_mod_cast Int.lt_ediv_add_one_mul_self c hN
  have g1 : (b.r : ℝ) / N ≤ ((-((-b.r) / N) : ℤ) : ℝ) := by
    exact ProvedX.le_cdiv b.r N hN
  have hxe := abs_le.1 (hx e)
  push_cast
  have e1 : x e / N - ((c / N : ℤ) : ℝ) / 2 ^ P = (x e - c / 2 ^ P) / N + ((c : ℝ) / N - (c / N : ℤ)) / 2 ^ P := by
    field_simp; ring
  rw [e1, abs_le]
  have k1 : -((b.r : ℝ) / 2 ^ P) / N ≤ (x e - c / 2 ^ P) / N := div_le_div_of_nonneg_right hxe.1 hNr.le
  have k2 : (x e - c / 2 ^ P) / N ≤ ((b.r : ℝ) / 2 ^ P) / N := div_le_div_of_nonneg_right hxe.2 hNr.le
  have k3 : 0 ≤ ((c : ℝ) / N - (c / N : ℤ)) / 2 ^ P := div_nonneg (by linarith) hq.le
  have k4 : ((c : ℝ) / N - (c / N : ℤ)) / 2 ^ P ≤ 1 / 2 ^ P := div_le_div_of_nonneg_right (by linarith) hq.le
  have k5 : ((b.r : ℝ) / 2 ^ P) / N ≤ ((-((-b.r) / N) : ℤ) : ℝ) / 2 ^ P := by
    calc ((b.r : ℝ) / 2 ^ P) / N = ((b.r : ℝ) / N) / 2 ^ P := by ring
      _ ≤ _ := div_le_div_of_nonneg_right g1 hq.le
  have e2 : (((-((-b.r) / N) : ℤ) : ℝ) + 1) / 2 ^ P = ((-((-b.r) / N) : ℤ) : ℝ) / 2 ^ P + 1 / 2 ^ P := add_div _ _ _
  push_cast at e2 k5
  rw [e2]
  rw [neg_div] at k1
  constructor <;> linarith

/-- Reciprocal of a positive interval. -/
theorem recip_sound (lo hi : ℤ) (hlo : 0 < lo) (s : ℝ) (h : Iv.mem P s ⟨lo, hi⟩) : Iv.mem P (1 / s) (recip lo hi) := by
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have hq := two_pow_P_pos
  have hlor : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hs : 0 < s := lt_of_lt_of_le (div_pos hlor hq) h1
  have hhir : (0 : ℝ) < hi := by
    have : (0 : ℝ) < hi / 2 ^ P := hs.trans_le h2
    exact (div_pos_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2 hq.le))
  have hhi : 0 < hi := by exact_mod_cast hhir
  have hQ : ((2 ^ (2 * P) : ℤ) : ℝ) = 2 ^ P * 2 ^ P := by push_cast; ring
  constructor
  · simp only [recip]
    have f1 : (((2 ^ (2 * P) / hi : ℤ)) : ℝ) ≤ (2 ^ (2 * P) : ℤ) / (hi : ℝ) := by
      rw [le_div_iff₀ hhir]; exact_mod_cast Int.ediv_mul_le _ hhi.ne'
    rw [hQ] at f1
    calc ((2 ^ (2 * P) / hi : ℤ) : ℝ) / 2 ^ P ≤ 2 ^ P * 2 ^ P / hi / 2 ^ P := div_le_div_of_nonneg_right f1 hq.le
      _ = 1 / (hi / 2 ^ P) := by field_simp
      _ ≤ 1 / s := one_div_le_one_div_of_le hs h2
  · simp only [recip]
    have f1 : (2 ^ (2 * P) : ℤ) / (lo : ℝ) ≤ ((-((-(2 ^ (2 * P) : ℤ)) / lo) : ℤ) : ℝ) := ProvedX.le_cdiv _ lo hlo
    rw [hQ] at f1
    calc 1 / s ≤ 1 / (lo / 2 ^ P) := one_div_le_one_div_of_le (div_pos hlor hq) h1
      _ = 2 ^ P * 2 ^ P / lo / 2 ^ P := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right f1 hq.le

theorem neg_div_mono {a x y : ℝ} (ha : a ≤ 0) (hx : 0 < x) (hxy : x ≤ y) : a / x ≤ a / y := by
  rw [div_le_div_iff₀ hx (hx.trans_le hxy)]; nlinarith

/-- Quotient bounds for both numerator signs (the Cauchy–Schwarz denominator lower bound `L` is used only through `0 < L ≤ s`). -/
theorem ratio_sound (Nl Nh L U : ℤ) (hL : 0 < L) (n s : ℝ) (hn : Iv.mem P n ⟨Nl, Nh⟩) (hs : Iv.mem P s ⟨L, U⟩) :
    Iv.mem P (n / s) (ratio Nl Nh L U) := by
  obtain ⟨n1, n2⟩ := hn; obtain ⟨s1, s2⟩ := hs
  simp only at n1 n2 s1 s2
  have hq := two_pow_P_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hsp : 0 < s := lt_of_lt_of_le (div_pos hLr hq) s1
  have hUr : (0 : ℝ) < U := by
    have : (0 : ℝ) < U / 2 ^ P := hsp.trans_le s2
    exact (div_pos_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.2 hq.le))
  have hU : 0 < U := by exact_mod_cast hUr
  have floor_le : ∀ (m D : ℤ), 0 < D → ((m * 2 ^ P / D : ℤ) : ℝ) / 2 ^ P ≤ (m : ℝ) / D := by
    intro m D hD
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have : ((m * 2 ^ P / D : ℤ) : ℝ) ≤ ((m * 2 ^ P : ℤ) : ℝ) / D := by
      rw [le_div_iff₀ hDr]; exact_mod_cast Int.ediv_mul_le _ hD.ne'
    calc ((m * 2 ^ P / D : ℤ) : ℝ) / 2 ^ P ≤ ((m * 2 ^ P : ℤ) : ℝ) / D / 2 ^ P := div_le_div_of_nonneg_right this hq.le
      _ = (m : ℝ) / D := by push_cast; field_simp
  have le_ceil : ∀ (m D : ℤ), 0 < D → (m : ℝ) / D ≤ ((-((-(m * 2 ^ P)) / D) : ℤ) : ℝ) / 2 ^ P := by
    intro m D hD
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have := ProvedX.le_cdiv (m * 2 ^ P) D hD
    calc (m : ℝ) / D = ((m * 2 ^ P : ℤ) : ℝ) / D / 2 ^ P := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right this hq.le
  -- n / s ≥ (Nl/2^P) / s
  have lo1 : ((Nl : ℝ) / 2 ^ P) / s ≤ n / s := div_le_div_of_nonneg_right n1 hsp.le
  have hi1 : n / s ≤ ((Nh : ℝ) / 2 ^ P) / s := div_le_div_of_nonneg_right n2 hsp.le
  constructor
  · simp only [ratio]
    split_ifs with hNl
    · -- Nl ≤ 0: (Nl/q)/s ≥ (Nl/q)/(L/q) = Nl / L
      have hNlr : (Nl : ℝ) ≤ 0 := by exact_mod_cast hNl
      have : (Nl : ℝ) / L ≤ ((Nl : ℝ) / 2 ^ P) / s := by
        rw [show (Nl : ℝ) / L = ((Nl : ℝ) / 2 ^ P) / (L / 2 ^ P) by field_simp]
        exact neg_div_mono (div_nonpos_of_nonpos_of_nonneg hNlr hq.le) (div_pos hLr hq) s1
      linarith [floor_le Nl L hL]
    · have hNlr : (0 : ℝ) ≤ Nl := by exact_mod_cast (le_of_lt (not_le.1 hNl))
      have : (Nl : ℝ) / U ≤ ((Nl : ℝ) / 2 ^ P) / s := by
        rw [show (Nl : ℝ) / U = ((Nl : ℝ) / 2 ^ P) / (U / 2 ^ P) by field_simp]
        exact div_le_div_of_nonneg_left (div_nonneg hNlr hq.le) hsp s2
      linarith [floor_le Nl U hU]
  · simp only [ratio]
    split_ifs with hNh
    · have hNhr : (0 : ℝ) ≤ Nh := by exact_mod_cast hNh
      have : ((Nh : ℝ) / 2 ^ P) / s ≤ (Nh : ℝ) / L := by
        rw [show (Nh : ℝ) / L = ((Nh : ℝ) / 2 ^ P) / (L / 2 ^ P) by field_simp]
        exact div_le_div_of_nonneg_left (div_nonneg hNhr hq.le) (div_pos hLr hq) s1
      linarith [le_ceil Nh L hL]
    · have hNhr : (Nh : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hNh))
      have : ((Nh : ℝ) / 2 ^ P) / s ≤ (Nh : ℝ) / U := by
        rw [show (Nh : ℝ) / U = ((Nh : ℝ) / 2 ^ P) / (U / 2 ^ P) by field_simp]
        exact neg_div_mono (div_nonpos_of_nonpos_of_nonneg hNhr hq.le) hsp s2
      linarith [le_ceil Nh U hU]

end FiveAxioms.X.L2B
