import FiveAxioms.L2BPair
import FiveAxioms.L2BDefs

/-! Glue between the L2-B data checks and the real objects: weight boxes, list summaries. -/

open Finset

namespace FiveAxioms.X.L2B
open L2Data

attribute [local irreducible] P bdot kdot SL OFF

/-! ### `scaleTo` -/

theorem scaleTo_mem (n : ℤ) (s : ℕ) : |(n : ℝ) / 2 ^ s - (scaleTo n s : ℝ) / 2 ^ P| ≤ 1 / 2 ^ P := by
  have hq := two_pow_P_pos
  unfold scaleTo
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, s = P + m := ⟨s - P, by omega⟩
    rw [show P + m - P = m by omega]
    have hm : (0 : ℤ) < 2 ^ m := by positivity
    have hmr : (0 : ℝ) < 2 ^ m := by positivity
    have f1 : ((n / 2 ^ m : ℤ) : ℝ) * 2 ^ m ≤ n := by exact_mod_cast Int.ediv_mul_le n hm.ne'
    have f2 : (n : ℝ) < ((n / 2 ^ m : ℤ) + 1) * 2 ^ m := by exact_mod_cast Int.lt_ediv_add_one_mul_self n hm
    have e : (n : ℝ) / 2 ^ (P + m) - ((n / 2 ^ m : ℤ) : ℝ) / 2 ^ P = ((n : ℝ) / 2 ^ m - (n / 2 ^ m : ℤ)) / 2 ^ P := by
      rw [pow_add]; field_simp
    push_cast at e ⊢
    rw [e, abs_div, abs_of_pos hq]
    refine div_le_div_of_nonneg_right ?_ hq.le
    push_cast at f1 f2
    have g1 : ((n / 2 ^ m : ℤ) : ℝ) ≤ n / 2 ^ m := by rw [le_div_iff₀ hmr]; exact_mod_cast f1
    have g2 : (n : ℝ) / 2 ^ m < (n / 2 ^ m : ℤ) + 1 := by rw [div_lt_iff₀ hmr]; exact_mod_cast f2
    push_cast at g1 g2
    rw [abs_le]; constructor <;> linarith
  · have hP : (2 : ℝ) ^ P = 2 ^ s * 2 ^ (P - s) := by rw [← pow_add]; congr 1; omega
    have : (n : ℝ) / 2 ^ s - ((n * 2 ^ (P - s) : ℤ) : ℝ) / 2 ^ P = 0 := by
      push_cast; rw [hP]; field_simp; ring
    rw [this, abs_zero]; positivity

/-! ### List summaries -/

theorem lmaxNE_ge (l : List ℤ) (v : ℤ) (hv : v ∈ l) : v ≤ lmaxNE l := by
  cases l with
  | nil => simp at hv
  | cons x xs =>
    simp only [lmaxNE]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (foldl_max_ge xs v).1
    · exact (foldl_max_ge xs x).2 v hv

theorem foldl_min_le (l : List ℤ) (acc : ℤ) : l.foldl min acc ≤ acc ∧ ∀ v ∈ l, l.foldl min acc ≤ v := by
  induction l generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (min acc c)
    refine ⟨h1.trans (min_le_left _ _), fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h1.trans (min_le_right _ _)
    · exact h2 v hv

theorem lminNE_le (l : List ℤ) (v : ℤ) (hv : v ∈ l) : lminNE l ≤ v := by
  cases l with
  | nil => simp at hv
  | cons x xs =>
    simp only [lminNE]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (foldl_min_le xs v).1
    · exact (foldl_min_le xs x).2 v hv

/-- Membership in `vsel p l`: positions `k ≤ p`, `k ≠ p − 1`, `p ≥ 1`. -/
theorem mem_vsel (p : ℕ) (l : List ℤ) (k : ℕ) (hp : 1 ≤ p) (hk : k ≤ p) (hk' : k ≠ p - 1) (hl : p < l.length) :
    l.getD k 0 ∈ vsel p l := by
  unfold vsel
  rw [if_neg (by omega)]
  have hkl : k < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  rw [List.mem_iff_getElem]
  have htl : (l.take (p + 1)).length = p + 1 := by rw [List.length_take]; omega
  have hel : ((l.take (p + 1)).eraseIdx (p - 1)).length = p := by rw [List.length_eraseIdx]; simp only [htl]; split_ifs <;> omega
  by_cases hkp : k < p - 1
  · refine ⟨k, by omega, ?_⟩
    rw [List.getElem_eraseIdx, dif_pos hkp, List.getElem_take]
  · refine ⟨k - 1, by omega, ?_⟩
    rw [List.getElem_eraseIdx, dif_neg (by omega), List.getElem_take]
    congr 1; omega

theorem zipMax_getD (x y : List ℤ) (n k : ℕ) (hx : x.length = n) (hy : y.length = n) (hk : k < n) :
    (List.zipWith max x y).getD k 0 = max (x.getD k 0) (y.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (show k < x.length by omega),
    List.getElem?_eq_getElem (show k < y.length by omega), Option.map₂_some_some, Option.getD_some]

theorem zipMin_getD (x y : List ℤ) (n k : ℕ) (hx : x.length = n) (hy : y.length = n) (hk : k < n) :
    (List.zipWith min x y).getD k 0 = min (x.getD k 0) (y.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (show k < x.length by omega),
    List.getElem?_eq_getElem (show k < y.length by omega), Option.map₂_some_some, Option.getD_some]

theorem foldl_zipMax (n : ℕ) (rs : List (List ℤ)) (hr : ∀ r ∈ rs, r.length = n) (acc : List ℤ) (ha : acc.length = n) :
    (rs.foldl (List.zipWith max) acc).length = n ∧ ∀ k < n, acc.getD k 0 ≤ (rs.foldl (List.zipWith max) acc).getD k 0 ∧
      ∀ r ∈ rs, r.getD k 0 ≤ (rs.foldl (List.zipWith max) acc).getD k 0 := by
  induction rs generalizing acc with
  | nil => simp [ha]
  | cons r rs ih =>
    have hrl := hr r (by simp)
    have hl : (List.zipWith max acc r).length = n := by rw [List.length_zipWith, ha, hrl, min_self]
    obtain ⟨h1, h2⟩ := ih (fun r h => hr r (by simp [h])) _ hl
    refine ⟨h1, fun k hk => ?_⟩
    obtain ⟨h3, h4⟩ := h2 k hk
    rw [zipMax_getD acc r n k ha hrl hk] at h3
    refine ⟨(le_max_left _ _).trans h3, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h3
    · exact h4 x hx

theorem foldl_zipMin (n : ℕ) (rs : List (List ℤ)) (hr : ∀ r ∈ rs, r.length = n) (acc : List ℤ) (ha : acc.length = n) :
    (rs.foldl (List.zipWith min) acc).length = n ∧ ∀ k < n, (rs.foldl (List.zipWith min) acc).getD k 0 ≤ acc.getD k 0 ∧
      ∀ r ∈ rs, (rs.foldl (List.zipWith min) acc).getD k 0 ≤ r.getD k 0 := by
  induction rs generalizing acc with
  | nil => simp [ha]
  | cons r rs ih =>
    have hrl := hr r (by simp)
    have hl : (List.zipWith min acc r).length = n := by rw [List.length_zipWith, ha, hrl, min_self]
    obtain ⟨h1, h2⟩ := ih (fun r h => hr r (by simp [h])) _ hl
    refine ⟨h1, fun k hk => ?_⟩
    obtain ⟨h3, h4⟩ := h2 k hk
    rw [zipMin_getD acc r n k ha hrl hk] at h3
    refine ⟨h3.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h3.trans (min_le_right _ _)
    · exact h4 x hx

theorem colMax_spec (n : ℕ) (rows : List (List ℤ)) (hne : rows ≠ []) (hr : ∀ r ∈ rows, r.length = n) :
    (colMax rows).length = n ∧ ∀ k < n, ∀ r ∈ rows, r.getD k 0 ≤ (colMax rows).getD k 0 := by
  cases rows with
  | nil => exact absurd rfl hne
  | cons r rs =>
    obtain ⟨h1, h2⟩ := foldl_zipMax n rs (fun x h => hr x (by simp [h])) r (hr r (by simp))
    refine ⟨h1, fun k hk x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (h2 k hk).1
    · exact (h2 k hk).2 x hx

theorem colMin_spec (n : ℕ) (rows : List (List ℤ)) (hne : rows ≠ []) (hr : ∀ r ∈ rows, r.length = n) :
    (colMin rows).length = n ∧ ∀ k < n, ∀ r ∈ rows, (colMin rows).getD k 0 ≤ r.getD k 0 := by
  cases rows with
  | nil => exact absurd rfl hne
  | cons r rs =>
    obtain ⟨h1, h2⟩ := foldl_zipMin n rs (fun x h => hr x (by simp [h])) r (hr r (by simp))
    refine ⟨h1, fun k hk x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (h2 k hk).1
    · exact (h2 k hk).2 x hx

/-- `colMax`/`colMin` over the 8 × 63 table of a function. -/
theorem tab_spec (F : ℕ → ℕ → ℤ) :
    let rows := (List.range 8).map fun t => (List.range 63).map fun k => F t k
    (colMax rows).length = 63 ∧ (colMin rows).length = 63 ∧
      ∀ t < 8, ∀ k < 63, (colMin rows).getD k 0 ≤ F t k ∧ F t k ≤ (colMax rows).getD k 0 := by
  intro rows
  have hne : rows ≠ [] := by simp [rows]
  have hr : ∀ r ∈ rows, r.length = 63 := by simp [rows]
  obtain ⟨a1, a2⟩ := colMax_spec 63 rows hne hr
  obtain ⟨b1, b2⟩ := colMin_spec 63 rows hne hr
  refine ⟨a1, b1, fun t ht k hk => ?_⟩
  have hm : (List.range 63).map (fun k => F t k) ∈ rows := List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
  have hg : ((List.range 63).map fun k => F t k).getD k 0 = F t k := by simp [hk]
  exact ⟨hg ▸ b2 k hk _ hm, hg ▸ a2 k hk _ hm⟩

theorem redH_ge (l : List ℤ) (hl : l.length = 63) (p k : ℕ) (hp1 : 1 ≤ p) (hp : p < 63) (hk : k ≤ p) (hk' : k ≠ p - 1) :
    l.getD k 0 ≤ (redH l).getD p 0 := by
  unfold redH
  have hr : (List.range 63).getD p 0 = p := by simp [hp]
  rw [getD_map_lt _ _ _ 0 _ (by rw [List.length_range]; exact hp), hr]
  exact lmaxNE_ge _ _ (mem_vsel p l k hp1 hk hk' (by omega))

theorem redL_le (l : List ℤ) (hl : l.length = 63) (p k : ℕ) (hp1 : 1 ≤ p) (hp : p < 63) (hk : k ≤ p) (hk' : k ≠ p - 1) :
    (redL l).getD p 0 ≤ l.getD k 0 := by
  unfold redL
  have hr : (List.range 63).getD p 0 = p := by simp [hp]
  rw [getD_map_lt _ _ _ 0 _ (by rw [List.length_range]; exact hp), hr]
  exact lminNE_le _ _ (mem_vsel p l k hp1 hk hk' (by omega))

/-! ### Weights -/

theorem box_scale (F : ℕ → ℤ) (s : ℕ) :
    BMem ⟨(List.range 64).map fun e => scaleTo (F e) s, 1⟩ (fun e : Fin 64 => (F e : ℝ) / 2 ^ s) := by
  intro e
  have he : (e : ℕ) < (List.range 64).length := by simp
  simp only
  rw [getD_map_lt _ _ _ 0 _ he]
  have : (List.range 64).getD e 0 = e := by simp
  rw [this]; push_cast; exact scaleTo_mem _ _

section
variable (D : L2Data)

/-- The weights the data denotes (generic form of `L2B.D0.θ`). -/
noncomputable def L2Data.θg : X.L2W 8 63 64 :=
  { D.l1.θ with
    Wv := fun a f => (wget D.vI a.val f.val : ℚ) / 2 ^ D.sv
    Wo := fun a f => (wget D.oI a.val f.val : ℚ) / 2 ^ D.so
    g2 := fun e => (D.gI.getD e.val 0 : ℚ) / 2 ^ D.sg
    b2 := fun e => (D.bI.getD e.val 0 : ℚ) / 2 ^ D.sb
    Wq2 := fun a f => (wget D.qI a.val f.val : ℚ) / 2 ^ D.sq
    Wk2 := fun a f => (wget D.kI a.val f.val : ℚ) / 2 ^ D.sk }

/-- Real matrices: `OV = Wv Wo`, `Mq = Wq2 / √64`, `Mk = Wk2`; LN2 affine. -/
noncomputable def L2Data.OVr : Fin 64 → Fin 64 → ℝ := fun e f => ∑ h, ((D.θg.Wv e h : ℚ) : ℝ) * ((D.θg.Wo h f : ℚ) : ℝ)
noncomputable def L2Data.Mq : Fin 64 → Fin 64 → ℝ := fun e f => ((D.θg.Wq2 e f : ℚ) : ℝ) / 8
noncomputable def L2Data.Mk : Fin 64 → Fin 64 → ℝ := fun e f => ((D.θg.Wk2 e f : ℚ) : ℝ)
noncomputable def L2Data.gv : Vec := fun e => ((D.θg.g2 e : ℚ) : ℝ)
noncomputable def L2Data.bv : Vec := fun e => ((D.θg.b2 e : ℚ) : ℝ)

/-- The weight checks, for all columns. -/
def L2Data.WOk : Prop := (∀ f < 64, D.chkCol f = true) ∧ D.chkG = true

theorem L2Data.ovI_real (e f : Fin 64) : ((D.ovI e f : ℤ) : ℝ) / 2 ^ (D.sv + D.so) = D.OVr e f := by
  simp only [ovI, OVr, θg]
  rw [lsum_eq, List.length_map, List.length_range]
  push_cast
  rw [Finset.sum_div, ← sum_fin_range]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : (List.range 64).getD h 0 = h := by simp
  rw [getD_map_lt _ _ _ 0 _ (by simp), this, pow_add]; push_cast; field_simp

theorem L2Data.ov_cols (hW : D.WOk) (f : Fin 64) :
    D.ovC.getD f ⟨0, 0, 0, 0⟩ = (D.ovBox f).pR ∧ (D.ovBox f).ok = true ∧ BMem (D.ovBox f) (fun e => D.OVr e f) := by
  have h := hW.1 f f.isLt
  simp only [chkCol, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, ?_⟩
  have hf : (fun e : Fin 64 => D.OVr e f) = fun e : Fin 64 => ((D.ovI e f : ℤ) : ℝ) / 2 ^ (D.sv + D.so) := by
    funext e; rw [ovI_real]
  rw [hf]; exact box_scale (fun e => D.ovI e f) (D.sv + D.so)

theorem L2Data.q_cols (hW : D.WOk) (f : Fin 64) :
    D.qC.getD f ⟨0, 0, 0, 0⟩ = (D.qBox f).pR ∧ (D.qBox f).ok = true ∧ BMem (D.qBox f) (fun e => D.Mq e f) := by
  have h := hW.1 f f.isLt
  simp only [chkCol, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, ?_⟩
  have hf : (fun e : Fin 64 => D.Mq e f) = fun e : Fin 64 => ((wget D.qI e f : ℤ) : ℝ) / 2 ^ (D.sq + 3) := by
    funext e; simp only [Mq, Mk, gv, bv, θg]; push_cast; rw [pow_add]; ring
  rw [hf]; exact box_scale (fun e => wget D.qI e f) (D.sq + 3)

theorem L2Data.k_cols (hW : D.WOk) (f : Fin 64) :
    D.kC.getD f ⟨0, 0, 0, 0⟩ = (D.kBox f).pR ∧ (D.kBox f).ok = true ∧ BMem (D.kBox f) (fun e => D.Mk e f) := by
  have h := hW.1 f f.isLt
  simp only [chkCol, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, ?_⟩
  have hf : (fun e : Fin 64 => D.Mk e f) = fun e : Fin 64 => ((wget D.kI e f : ℤ) : ℝ) / 2 ^ D.sk := by
    funext e; simp only [Mq, Mk, gv, bv, θg]; push_cast; ring
  rw [hf]; exact box_scale (fun e => wget D.kI e f) D.sk

/-- Rows of `Mq`, as columns of its transpose. -/
theorem L2Data.q_rows (hW : D.WOk) (e : Fin 64) :
    D.qR.getD e ⟨0, 0, 0, 0⟩ = (D.qRBox e).pR ∧ (D.qRBox e).ok = true ∧ BMem (D.qRBox e) (fun f => D.Mq e f) := by
  have h := hW.1 e e.isLt
  simp only [chkCol, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.2, h.1.1.2, ?_⟩
  have hf : (fun f : Fin 64 => D.Mq e f) = fun f : Fin 64 => ((wget D.qI e f : ℤ) : ℝ) / 2 ^ (D.sq + 3) := by
    funext f; simp only [Mq, Mk, gv, bv, θg]; push_cast; rw [pow_add]; ring
  rw [hf]; exact box_scale (fun f => wget D.qI e f) (D.sq + 3)

theorem L2Data.k_rows (hW : D.WOk) (e : Fin 64) :
    D.kR.getD e ⟨0, 0, 0, 0⟩ = (D.kRBox e).pR ∧ (D.kRBox e).ok = true ∧ BMem (D.kRBox e) (fun f => D.Mk e f) := by
  have h := hW.1 e e.isLt
  simp only [chkCol, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2, h.2, ?_⟩
  have hf : (fun f : Fin 64 => D.Mk e f) = fun f : Fin 64 => ((wget D.kI e f : ℤ) : ℝ) / 2 ^ D.sk := by
    funext f; simp only [Mq, Mk, gv, bv, θg]; push_cast; ring
  rw [hf]; exact box_scale (fun f => wget D.kI e f) D.sk

theorem L2Data.g2_mem (hW : D.WOk) : D.g2.ok = true ∧ BMem D.g2 D.gv := by
  have h := hW.2
  simp only [chkG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1.1.1.1.1.2, ?_⟩
  rw [h.1.1.1.1.1.1.1.1]
  have hf : (fun e : Fin 64 => D.gv e) = fun e : Fin 64 => ((D.gI.getD e 0 : ℤ) : ℝ) / 2 ^ D.sg := by
    funext e; simp only [Mq, Mk, gv, bv, θg]; push_cast; ring
  rw [show D.gv = fun e => D.gv e from rfl, hf]; exact box_scale (fun e => D.gI.getD e 0) D.sg

theorem L2Data.b2_mem (hW : D.WOk) : D.b2.ok = true ∧ BMem D.b2 D.bv := by
  have h := hW.2
  simp only [chkG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1.1.1.1.2, ?_⟩
  rw [h.1.1.1.1.1.1.1.2]
  have hf : (fun e : Fin 64 => D.bv e) = fun e : Fin 64 => ((D.bI.getD e 0 : ℤ) : ℝ) / 2 ^ D.sb := by
    funext e; simp only [Mq, Mk, gv, bv, θg]; push_cast; ring
  rw [show D.bv = fun e => D.bv e from rfl, hf]; exact box_scale (fun e => D.bI.getD e 0) D.sb

theorem L2Data.lens (hW : D.WOk) : D.ovC.length = 64 ∧ D.qC.length = 64 ∧ D.kC.length = 64 ∧ D.qR.length = 64 ∧ D.kR.length = 64 := by
  have h := hW.2
  simp only [chkG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end

/-! ### Vertices -/

theorem P_eq : P = 26 := by unfold P; rfl

theorem ok_len {b : Bx} (h : b.ok = true) : b.c.length = 64 := by
  simp only [Bx.ok, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem emul_len {x y : Bx} (hx : x.c.length = 64) (hy : y.c.length = 64) : (emul x y).c.length = 64 := by
  show (List.zipWith _ x.c y.c).length = 64
  rw [List.length_zipWith, hx, hy, min_self]

theorem sub_len {x y : Bx} (hx : x.c.length = 64) (hy : y.c.length = 64) : (sub x y).c.length = 64 := by
  show (List.zipWith _ x.c y.c).length = 64
  rw [List.length_zipWith, hx, hy, min_self]

theorem matvec_len (x : Bx) {cols : List PB} (h : cols.length = 64) : (matvec x cols).c.length = 64 := by
  show (List.map _ (List.map _ cols)).length = 64
  rw [List.length_map, List.length_map, h]

theorem fin8 (t : Fin 8) : (⟨(t : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
theorem fin63 (k : Fin 63) : (⟨(k : ℕ) % 63, Nat.mod_lt _ (by norm_num)⟩ : Fin 63) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
theorem fin64 (e : Fin 64) : (⟨(e : ℕ) % 64, Nat.mod_lt _ (by norm_num)⟩ : Fin 64) = e := Fin.ext (Nat.mod_eq_of_lt e.isLt)

/-- A scale-`2^24` interval as a scale-`2^26` centre/radius. -/
theorem iv24_box (x : ℝ) (I : Iv) (h : Iv.mem 24 x I) :
    |x - (((I.lo + I.hi) * 2 : ℤ) : ℝ) / 2 ^ P| ≤ ((max (I.hi * 4 - (I.lo + I.hi) * 2) ((I.lo + I.hi) * 2 - I.lo * 4) : ℤ) : ℝ) / 2 ^ P := by
  obtain ⟨h1, h2⟩ := h
  rw [P_eq]
  have e1 : (I.lo : ℝ) / 2 ^ 24 = ((I.lo * 4 : ℤ) : ℝ) / 2 ^ 26 := by push_cast; ring
  have e2 : (I.hi : ℝ) / 2 ^ 24 = ((I.hi * 4 : ℤ) : ℝ) / 2 ^ 26 := by push_cast; ring
  rw [e1] at h1; rw [e2] at h2
  rw [abs_le]; constructor
  · have : ((((I.lo + I.hi) * 2 - I.lo * 4) : ℤ) : ℝ) ≤ ((max (I.hi * 4 - (I.lo + I.hi) * 2) ((I.lo + I.hi) * 2 - I.lo * 4) : ℤ) : ℝ) :=
      Int.cast_le.2 (le_max_right _ _)
    push_cast at this h1 ⊢; linarith [div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2 ^ 26)]
  · have : (((I.hi * 4 - (I.lo + I.hi) * 2) : ℤ) : ℝ) ≤ ((max (I.hi * 4 - (I.lo + I.hi) * 2) ((I.lo + I.hi) * 2 - I.lo * 4) : ℤ) : ℝ) :=
      Int.cast_le.2 (le_max_left _ _)
    push_cast at this h2 ⊢; linarith [div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2 ^ 26)]

section
variable (D : L2Data)

/-- The A8 layer-1 checks. -/
def L2Data.L1Ok : Prop := D.l1.prec = 24 ∧ (∀ t k, D.l1.chkVec t k = true) ∧ D.l1.chkCols = true ∧ (∀ b i, D.l1.chkQuery b i = true) ∧
  0 < D.l1.sd ∧ ((D.l1.sd : ℕ) : ℝ) ^ 2 = ((64 : ℕ) : ℝ)

theorem L2Data.ul_eq (h1 : D.L1Ok) (t : Fin 8) (k : Fin 63) : D.l1.ul t k = List.ofFn (D.l1.uIv t k) := by
  have h := h1.2.1 t k
  simp only [X.L1Data.chkVec, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

theorem L2Data.uBox_mem (h1 : D.L1Ok) (t : Fin 8) (k : Fin 63) : BMem (D.uBox t k) (D.θg.toL1W.u t k) := by
  intro e
  have hu := ProvedX.u_mem D.l1 (by norm_num) t k (h1.2.1 t k) e
  rw [h1.1] at hu
  simp only [uBox, fin8, fin63, ul_eq D h1 t k]
  have he : (e : ℕ) < (List.ofFn (D.l1.uIv t k)).length := by simp
  rw [getD_map_lt _ _ _ ⟨0, 0⟩ _ he]
  have hg : (List.ofFn (D.l1.uIv t k)).getD e ⟨0, 0⟩ = D.l1.uIv t k e := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, List.getElem_ofFn]; rfl
  rw [hg]
  refine (iv24_box _ _ hu).trans (div_le_div_of_nonneg_right (Int.cast_le.2 (le_lmax _ _ ?_)) two_pow_P_pos.le)
  refine List.mem_map.2 ⟨D.l1.uIv t k e, ?_, rfl⟩
  rw [List.mem_ofFn]; exact ⟨e, rfl⟩

/-- The layer-1 value-output vector as a matrix product with `OV`. -/
theorem L2Data.v1_eq (t : Fin 8) (k : Fin 63) : D.θg.v1 t k = mv (D.θg.toL1W.u t k) D.OVr := by
  funext f
  simp only [X.L2W.v1, vm, mv, OVr, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => by ring

theorem L2Data.cols_hyp_ov (hW : D.WOk) : ∀ f : Fin 64, D.ovC.getD f ⟨0, 0, 0, 0⟩ = (D.ovBox f).pR ∧ (D.ovBox f).ok = true ∧
    BMem (D.ovBox f) (fun e => D.OVr e f) := D.ov_cols hW

/-- Vertex facts: boxes of `v1`, `P v = cent v1`, `AQ = (g ⊙ P v) Mq`, `AK = (g ⊙ P v) Mk`. -/
theorem L2Data.vert_mem (hW : D.WOk) (h1 : D.L1Ok) (t : Fin 8) (k : Fin 63) (hv : D.chkVert t k = true) :
    let pv := (D.vBoxes t k).1
    let aq := (D.vBoxes t k).2.1
    let ak := (D.vBoxes t k).2.2
    pv.ok = true ∧ aq.ok = true ∧ ak.ok = true ∧
    (D.vget t k).pvF = pv.pF ∧ (D.vget t k).pvR = pv.pR ∧ (D.vget t k).aqv = aq.pF ∧ (D.vget t k).akv = ak.pR ∧
    BMem pv (X.cent (D.θg.v1 t k)) ∧ BMem aq (mv (hd D.gv (X.cent (D.θg.v1 t k))) D.Mq) ∧
    BMem ak (mv (hd D.gv (X.cent (D.θg.v1 t k))) D.Mk) := by
  intro pv aq ak
  simp only [chkVert, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu, hg⟩, hp⟩, hq⟩, hk⟩, e1⟩, e2⟩, e3⟩, e4⟩ := hv
  obtain ⟨l1, l2, l3, -, -⟩ := D.lens hW
  have mu := D.uBox_mem h1 t k
  have mv1 : BMem (D.v1Box t k) (D.θg.v1 t k) := by
    rw [v1_eq]; exact matvec_sound _ hu _ mu _ _ _ l1 (D.ov_cols hW)
  have mpv : BMem pv (X.cent (D.θg.v1 t k)) := cent_sound _ (by simp only [v1Box, matvec, ivBox, List.length_map, l1]) _ mv1
  obtain ⟨g2ok, mg2⟩ := D.g2_mem hW
  have mg : BMem (emul pv D.g2) (hd D.gv (X.cent (D.θg.v1 t k))) := by
    have := emul_sound pv D.g2 (ok_len hp) (ok_len g2ok) _ _ mpv mg2
    convert this using 1; funext e; simp only [hd]; ring
  exact ⟨hp, hq, hk, e1, e2, e3, e4, mpv, matvec_sound _ hg _ mg _ _ _ l2 (D.q_cols hW),
    matvec_sound _ hg _ mg _ _ _ l3 (D.k_cols hW)⟩

end

/-! ### Packed facts -/

/-- `p` is the forward pack of an in-range box enclosing `x`. -/
def PF (p : PB) (x : Vec) : Prop := ∃ b : Bx, p = b.pF ∧ b.ok = true ∧ BMem b x
/-- `p` is the reversed pack of an in-range box enclosing `x`. -/
def PR (p : PB) (x : Vec) : Prop := ∃ b : Bx, p = b.pR ∧ b.ok = true ∧ BMem b x

theorem bdot_PF_PR {p q : PB} {x y : Vec} (hp : PF p x) (hq : PR q y) : Iv.mem P (dt x y) (bdot p q) := by
  obtain ⟨b, rfl, hb, mb⟩ := hp; obtain ⟨c, rfl, hc, mc⟩ := hq
  exact bdot_sound b c hb hc x y mb mc

theorem llo_shi (L s : ℤ) (h : 0 < (if 0 < L then L * 2 ^ P / (64 * s) else 0)) : 0 < s := by
  split_ifs at h with hL
  · by_contra hs
    push_neg at hs
    have := Int.ediv_nonpos_of_nonneg_of_nonpos (mul_nonneg hL.le (by positivity : (0 : ℤ) ≤ 2 ^ P)) (by omega : 64 * s ≤ 0)
    omega
  · omega

section
variable (D : L2Data)

theorem L2Data.vert_PF (hW : D.WOk) (h1 : D.L1Ok) (t : Fin 8) (k : Fin 63) (hv : D.chkVert t k = true) :
    PF (D.vget t k).pvF (X.cent (D.θg.v1 t k)) ∧ PR (D.vget t k).pvR (X.cent (D.θg.v1 t k)) ∧
    PF (D.vget t k).aqv (mv (hd D.gv (X.cent (D.θg.v1 t k))) D.Mq) ∧
    PR (D.vget t k).akv (mv (hd D.gv (X.cent (D.θg.v1 t k))) D.Mk) := by
  obtain ⟨hp, hq, hk, e1, e2, e3, e4, m1, m2, m3⟩ := D.vert_mem hW h1 t k hv
  exact ⟨⟨_, e1, hp, m1⟩, ⟨_, e2, hp, m1⟩, ⟨_, e3, hq, m2⟩, ⟨_, e4, hk, m3⟩⟩

/-! ### Atoms -/

theorem L2Data.e0Box_mem (b : Fin 8) (j : Fin 63) : BMem (D.e0Box b j) (D.θg.e0 b j) := by
  have := box_scale (fun e => D.l1.eI b ⟨e % 64, Nat.mod_lt _ (by norm_num)⟩ + D.l1.pI j ⟨e % 64, Nat.mod_lt _ (by norm_num)⟩) D.l1.sx
  simp only [e0Box, fin8, fin63]
  convert this using 1
  funext e
  simp only [X.L2W.e0, θg, X.L1Data.θ, fin64]; push_cast; ring

theorem L2Data.prv_val (j : Fin 63) : ((X.prv j : Fin 63) : ℕ) = (j : ℕ) - 1 := rfl

/-- Real per-atom objects. -/
noncomputable def L2Data.kap (a b : Fin 8) (j : Fin 63) : Vec := D.θg.R1 a b j
noncomputable def L2Data.Qv (a b : Fin 8) (j : Fin 63) : Vec := mv (D.θg.ell (D.kap a b j)) D.Mq
noncomputable def L2Data.Kv (a b : Fin 8) (j : Fin 63) : Vec := mv (D.θg.ell (D.kap a b j)) D.Mk

theorem L2Data.ell_eq (y : Vec) : D.θg.ell y = fun e => D.gv e * X.ln0 lnEps y e + D.bv e := rfl

/-- Box facts of atom `(a, b, j)` from its check and the vertex check of `(a, j − 1)`. -/
theorem L2Data.atom_PF (hW : D.WOk) (h1 : D.L1Ok) (a b : Fin 8) (j : Fin 63) (hv : D.chkVert a (X.prv j) = true)
    (ha : D.chkAtom a b j = true) (qMv : Vec) (hqM : BMem (D.qM b j) qMv) (hqMl : (D.qM b j).c.length = 64) :
    let h := D.aget j a b
    let κ := D.kap a b j
    PF h.pkF (X.cent κ) ∧ PR h.pkR (X.cent κ) ∧ PR h.kv (D.Kv a b j) ∧ PF h.qm (fun f => D.Qv a b j f - qMv f) ∧
    PF h.wk (wvec D.gv D.Mk (D.Qv a b j)) ∧ PR h.wq (wvec D.gv D.Mq (D.Kv a b j)) ∧
    PF h.aq (mv (hd D.gv (X.cent κ)) D.Mq) ∧ PR h.ak (mv (hd D.gv (X.cent κ)) D.Mk) ∧
    Iv.mem P (X.sig lnEps κ) ⟨h.slo, h.shi⟩ ∧ 0 < h.slo := by
  intro h κ
  simp only [chkAtom, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okell, okg⟩, okpk⟩, okqv⟩, okkv⟩, okaq⟩, okak⟩, okwk⟩, okwq⟩, okqm⟩, epkF⟩, epkR⟩, ekv⟩, eqm⟩, ewk⟩, ewq⟩, eaq⟩, eak⟩, hslo⟩, hs1⟩, hs2⟩, hmd0⟩, hmd⟩, hpk0⟩, hpk⟩, hsup0⟩, hsup⟩, hllo⟩, hllo0⟩, hlm⟩, hbk⟩, -⟩ := ha
  obtain ⟨l1, l2, l3, l4, l5⟩ := D.lens hW
  obtain ⟨g2ok, mg2⟩ := D.g2_mem hW
  obtain ⟨b2ok, mb2⟩ := D.b2_mem hW
  -- κ and its centring
  have hvu : (D.uBox a (X.prv j)).ok = true := by
    simp only [chkVert, Bool.and_eq_true] at hv; exact hv.1.1.1.1.1.1.1.1
  have mv1 : BMem (D.v1Box a (X.prv j)) (D.θg.v1 a (X.prv j)) := by
    rw [v1_eq]; exact matvec_sound _ hvu _ (D.uBox_mem h1 a _) _ _ _ l1 (D.ov_cols hW)
  have mkap : BMem (add (D.e0Box b j) (D.v1Box a ((j : ℕ) - 1))) κ :=
    add_sound _ _ (by simp [e0Box]) (by simp [v1Box, matvec, ivBox, l1]) _ _ (D.e0Box_mem b j) mv1
  have mpk : BMem (D.chain a b j h.slo h.shi).pk (X.cent κ) := cent_sound _ (by simp [add, e0Box, v1Box, matvec, ivBox, l1]) _ mkap
  set C := D.chain a b j h.slo h.shi with hC
  have hPF : PF h.pkF (X.cent κ) := ⟨_, epkF, okpk, mpk⟩
  have hPR : PR h.pkR (X.cent κ) := ⟨_, epkR, okpk, mpk⟩
  have hn2 : Iv.mem P (X.nrm (X.cent κ) ^ 2) (bdot h.pkF h.pkR) := by rw [nrm_sq_dt]; exact bdot_PF_PR hPF hPR
  have hshi : 0 ≤ h.shi := by
    rw [hllo] at hllo0
    simp only [Llo, dens] at hllo0
    exact (llo_shi _ _ hllo0).le
  have hsig : Iv.mem P (X.sig lnEps κ) ⟨h.slo, h.shi⟩ := sig_bounds κ _ hn2 _ _ hslo hs1 hs2 hshi
  -- LN2 output
  have hrec := recip_sound h.slo h.shi hslo _ hsig
  have mnb : BMem (emul C.pk (scalBox (recip h.slo h.shi))) (fun e => X.cent κ e * (1 / X.sig lnEps κ)) :=
    emul_sound _ _ (ok_len okpk) (by simp [scalBox]) _ _ mpk (scalBox_sound _ _ hrec)
  have hnbl : (emul C.pk (scalBox (recip h.slo h.shi))).c.length = 64 := by
    simp [emul, scalBox, ok_len okpk]
  have mell : BMem C.ell (D.θg.ell κ) := by
    have m1 := emul_sound _ _ hnbl (ok_len g2ok) _ _ mnb mg2
    have m2 := add_sound _ _ (emul_len hnbl (ok_len g2ok)) (ok_len b2ok) _ _ m1 mb2
    have e : (fun e => X.cent κ e * (1 / X.sig lnEps κ) * D.gv e + D.bv e) = D.θg.ell κ := by
      funext e; rw [ell_eq]; simp only [X.ln0]; ring
    rw [e] at m2; exact m2
  have mqv : BMem C.qv (D.Qv a b j) := matvec_sound _ okell _ mell _ _ _ l2 (D.q_cols hW)
  have mkv : BMem C.kv (D.Kv a b j) := matvec_sound _ okell _ mell _ _ _ l3 (D.k_cols hW)
  have mg : BMem C.g (hd D.gv (X.cent κ)) := by
    have m := emul_sound _ _ (ok_len okpk) (ok_len g2ok) _ _ mpk mg2
    have e : (fun e => X.cent κ e * D.gv e) = hd D.gv (X.cent κ) := by funext e; simp only [hd]; ring
    rw [e] at m; exact m
  have maq : BMem C.aq (mv (hd D.gv (X.cent κ)) D.Mq) := matvec_sound _ okg _ mg _ _ _ l2 (D.q_cols hW)
  have mak : BMem C.ak (mv (hd D.gv (X.cent κ)) D.Mk) := matvec_sound _ okg _ mg _ _ _ l3 (D.k_cols hW)
  have mwk : BMem C.wk (wvec D.gv D.Mk (D.Qv a b j)) := by
    have m1 := matvec_sound C.qv okqv _ mqv D.kR (fun f e => D.Mk e f) D.kRBox l5 (D.k_rows hW)
    have m2 := emul_sound _ _ (matvec_len _ l5) (ok_len g2ok) _ _ m1 mg2
    have e : (fun e => (∑ f, D.Qv a b j f * D.Mk e f) * D.gv e) = wvec D.gv D.Mk (D.Qv a b j) := by
      funext e; simp only [wvec]; rw [mul_comm _ (D.gv e)]; exact congrArg (D.gv e * ·) (Finset.sum_congr rfl fun f _ => by ring)
    rw [e] at m2; exact m2
  have mwq : BMem C.wq (wvec D.gv D.Mq (D.Kv a b j)) := by
    have m1 := matvec_sound C.kv okkv _ mkv D.qR (fun f e => D.Mq e f) D.qRBox l4 (D.q_rows hW)
    have m2 := emul_sound _ _ (matvec_len _ l4) (ok_len g2ok) _ _ m1 mg2
    have e : (fun e => (∑ f, D.Kv a b j f * D.Mq e f) * D.gv e) = wvec D.gv D.Mq (D.Kv a b j) := by
      funext e; simp only [wvec]; rw [mul_comm _ (D.gv e)]; exact congrArg (D.gv e * ·) (Finset.sum_congr rfl fun f _ => by ring)
    rw [e] at m2; exact m2
  have mqm : BMem (sub C.qv (D.qM b j)) (fun f => D.Qv a b j f - qMv f) := sub_sound _ _ (ok_len okqv) hqMl _ _ mqv hqM
  exact ⟨hPF, hPR, ⟨_, ekv, okkv, mkv⟩, ⟨_, eqm, okqm, mqm⟩, ⟨_, ewk, okwk, mwk⟩, ⟨_, ewq, okwq, mwq⟩, ⟨_, eaq, okaq, maq⟩,
    ⟨_, eak, okak, mak⟩, hsig, hslo⟩

/-! ### Context decomposition of the layer-1 residual -/

theorem L2Data.attn_sum (θ : X.L1W 8 63 64) (c : Fin 63 → Fin 8) (j : Fin 63) : ∑ k, θ.attn c j k = 1 := by
  simp only [X.L1W.attn]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  apply div_self
  apply ne_of_gt
  exact Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, by simp⟩

theorem L2Data.attn_gt (θ : X.L1W 8 63 64) (c : Fin 63 → Fin 8) (j k : Fin 63) (h : ¬ k ≤ j) : θ.attn c j k = 0 := by
  simp only [X.L1W.attn, if_neg h]

/-- Keys mixed into position `j` other than `j − 1`: `V(j) = {k ≤ j, k ≠ j − 1}` (empty at `j = 0`). -/
def L2Data.Vset (j : Fin 63) : Finset (Fin 63) := Finset.univ.filter fun k => k ≤ j ∧ k ≠ X.prv j

theorem L2Data.Vset_zero (j : Fin 63) (hj : (j : ℕ) = 0) : Vset j = ∅ := by
  ext k; simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  intro hk hne; apply hne; ext; simp only [X.prv]; have : (k : ℕ) ≤ j := hk; omega

theorem L2Data.mem_Vset {j k : Fin 63} (h : k ∈ Vset j) : 1 ≤ (j : ℕ) ∧ (k : ℕ) ≤ j ∧ (k : ℕ) ≠ (j : ℕ) - 1 := by
  simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (k : ℕ) ≤ j := h1
  have h2' : (k : ℕ) ≠ (j : ℕ) - 1 := fun e => h2 (Fin.ext (by simp only [X.prv]; exact e))
  refine ⟨?_, h1', h2'⟩
  by_contra h0; push_neg at h0; omega

theorem L2Data.prv_notMem (j : Fin 63) : X.prv j ∉ Vset j := by simp [Vset]

theorem L2Data.h1_decomp (θ : X.L2W 8 63 64) (c : Fin 63 → Fin 8) (j : Fin 63) :
    θ.h1 c j = fun e => θ.R1 (c (X.prv j)) (c j) j e +
      ∑ k ∈ Vset j, θ.toL1W.attn c j k * (θ.v1 (c k) k e - θ.v1 (c (X.prv j)) (X.prv j) e) := by
  funext e
  simp only [X.L2W.h1, X.L2W.R1]
  have hs := attn_sum θ.toL1W c j
  have h2 : ∑ k ∈ Vset j, θ.toL1W.attn c j k * (θ.v1 (c k) k e - θ.v1 (c (X.prv j)) (X.prv j) e) =
      ∑ k, θ.toL1W.attn c j k * (θ.v1 (c k) k e - θ.v1 (c (X.prv j)) (X.prv j) e) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk
    rcases hk with hk | rfl
    · rw [attn_gt _ _ _ _ hk, zero_mul]
    · rw [sub_self, mul_zero]
  rw [h2]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  ring

theorem L2Data.lamI_ge (l : ℤ) : (l : ℝ) / 2 ^ 30 ≤ (lamI l : ℝ) / 2 ^ P := by
  simp only [lamI]
  rw [P_eq]
  have h16 : (0 : ℤ) < 2 ^ (30 - 26) := by norm_num
  have := Int.ediv_mul_le (-l) h16.ne'
  have h' : (((-l) / 2 ^ (30 - 26) : ℤ) : ℝ) * 2 ^ (30 - 26) ≤ ((-l : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h' ⊢
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_num at h' ⊢
  nlinarith

/-- Leak of position `j`: the mixing weight outside `j − 1` is at most `λ`. -/
theorem L2Data.leak_le (hL : D.L1Ok) (c : Fin 63 → Fin 8) (j : Fin 63) :
    ∑ k ∈ Vset j, D.θg.toL1W.attn c j k ≤ (D.lam (c (X.prv j)) (c j) j : ℝ) / 2 ^ P := by
  by_cases hj : (j : ℕ) = 0
  · rw [Vset_zero j hj, Finset.sum_empty]; simp [lam, hj]
  · have hs := attn_sum D.θg.toL1W c j
    have hsplit : ∑ k ∈ insert (X.prv j) (Vset j), D.θg.toL1W.attn c j k = ∑ k, D.θg.toL1W.attn c j k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Vset, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and_or, not_not] at hk
      obtain ⟨hk1, hk2⟩ := hk
      rcases hk2 with hk2 | hk2
      · exact attn_gt _ _ _ _ hk2
      · exact absurd hk2 hk1
    rw [Finset.sum_insert (prv_notMem j), hs] at hsplit
    have hleak := ProvedX.l1_leak_sound D.l1 hL.2.2.2.2.1 hL.2.2.2.2.2 hL.2.2.1 hL.2.1 hL.2.2.2.1 c j (X.prv j)
      (by simp only [X.prv]; omega)
    have e : D.θg.toL1W = D.l1.θ := rfl
    rw [e] at hsplit ⊢
    have hl := lamI_ge (D.l1.lam (c (X.prv j)) (c j) j)
    simp only [lam, if_neg hj, fin8, fin63]
    linarith

theorem L2Data.lam_nonneg (hL : D.L1Ok) (c : Fin 63 → Fin 8) (j : Fin 63) : 0 ≤ D.lam (c (X.prv j)) (c j) j := by
  have h := (Finset.sum_nonneg fun k _ => ProvedX.attn_nonneg D.θg.toL1W c j k).trans (D.leak_le hL c j)
  have : (0 : ℝ) ≤ (D.lam (c (X.prv j)) (c j) j : ℝ) := by
    have := mul_le_mul_of_nonneg_right h two_pow_P_pos.le
    rwa [zero_mul, div_mul_cancel₀ _ two_pow_P_pos.ne'] at this
  exact_mod_cast this

theorem L2Data.cent_decomp {ι : Type*} (V : Finset ι) (κ u : Vec) (w : ι → ℝ) (v : ι → Vec) :
    X.cent (fun e => κ e + ∑ k ∈ V, w k * (v k e - u e)) =
      fun e => X.cent κ e + ∑ k ∈ V, w k * (X.cent (v k) e - X.cent u e) := by
  funext e
  simp only [X.cent, X.mean]
  have h : ∑ i : Fin 64, (κ i + ∑ k ∈ V, w k * (v k i - u i)) =
      ∑ i, κ i + ∑ k ∈ V, w k * ((∑ i, v k i) - ∑ i, u i) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h]
  have h2 : ∑ k ∈ V, w k * ((v k e - (∑ i, v k i) / ((64 : ℕ) : ℝ)) - (u e - (∑ i, u i) / ((64 : ℕ) : ℝ))) =
      ∑ k ∈ V, w k * (v k e - u e) - (∑ k ∈ V, w k * ((∑ i, v k i) - ∑ i, u i)) / ((64 : ℕ) : ℝ) := by
    rw [Finset.sum_div V, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]; ring

/-- Vertex objects. -/
noncomputable def L2Data.pvec (t : Fin 8) (k : Fin 63) : Vec := X.cent (D.θg.v1 t k)

/-- Context direction of key `k` relative to `j − 1`. -/
noncomputable def L2Data.Dir (c : Fin 63 → Fin 8) (j k : Fin 63) : Vec := fun e => D.pvec (c k) k e - D.pvec (c (X.prv j)) (X.prv j) e

theorem L2Data.cent_h1 (c : Fin 63 → Fin 8) (j : Fin 63) :
    X.cent (D.θg.h1 c j) = fun e => X.cent (D.kap (c (X.prv j)) (c j) j) e + ∑ k ∈ Vset j, D.θg.toL1W.attn c j k * D.Dir c j k e := by
  rw [h1_decomp, cent_decomp]; rfl

theorem L2Data.mem_vset_list (j t k : ℕ) (ht : t < 8) (hj : 1 ≤ j) (hk : k ≤ j) (hk' : k ≠ j - 1) : (t, k) ∈ vset j := by
  simp only [vset, if_neg (show j ≠ 0 by omega), List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨t, ht, k, ⟨by omega, hk'⟩, rfl, rfl⟩

/-- Scalar facts of an atom check. -/
theorem L2Data.atom_scal (a b j : ℕ) (ha : D.chkAtom a b j = true) :
    let h := D.aget j a b
    let n2 := (D.dens a b j h).1
    let md2 := (D.dens a b j h).2.2
    0 ≤ h.maxd ∧ md2 * 2 ^ P ≤ h.maxd ^ 2 ∧ 0 ≤ h.pkn ∧ max n2.hi 0 * 2 ^ P ≤ h.pkn ^ 2 ∧ 0 < h.sup ∧
    100000 * (h.pkn + cdivP P (D.lam a b j * h.maxd)) ^ 2 + 64 * 2 ^ (2 * P) ≤ 6400000 * h.sup ^ 2 ∧
    h.llo = D.Llo a b j h ∧ 0 < h.llo ∧ h.lm = D.lam a b j ∧
    h.bk = bkt (lamP (D.l1.lam ⟨a % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨j % 63, Nat.mod_lt _ (by norm_num)⟩)) := by
  intro h n2 md2
  simp only [chkAtom, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okell, okg⟩, okpk⟩, okqv⟩, okkv⟩, okaq⟩, okak⟩, okwk⟩, okwq⟩, okqm⟩, epkF⟩, epkR⟩, ekv⟩, eqm⟩, ewk⟩, ewq⟩, eaq⟩, eak⟩, hslo⟩, hs1⟩, hs2⟩, hmd0⟩, hmd⟩, hpk0⟩, hpk⟩, hsup0⟩, hsup⟩, hllo⟩, hllo0⟩, hlm⟩, hbk⟩, -⟩ := ha
  exact ⟨hmd0, hmd, hpk0, hpk, hsup0, hsup, hllo, hllo0, hlm, hbk⟩

theorem L2Data.lin3 (A B C : ℝ) : (A - 2 * B + C) / 2 ^ P = A / 2 ^ P - 2 * (B / 2 ^ P) + C / 2 ^ P := by ring

theorem L2Data.dt_sub_right (u v v' : Vec) : dt u (fun e => v e - v' e) = dt u v - dt u v' := by
  rw [dt_comm, dt_sub_left, dt_comm v, dt_comm v']

theorem L2Data.le_lmaxNE_max (l : List ℤ) (x : ℤ) (hx : x ∈ l) : x ≤ max 0 (lmaxNE l) := (lmaxNE_ge l x hx).trans (le_max_right _ _)

/-- Denominator of the context residual: `σ(h1_j) ∈ [Llo, sup]` (Cauchy–Schwarz lower bound, triangle upper bound). -/
theorem L2Data.sig_h1 (hW : D.WOk) (hL : D.L1Ok) (hV : ∀ (t : Fin 8) (k : Fin 63), D.chkVert t k = true) (c : Fin 63 → Fin 8)
    (j : Fin 63) (ha : D.chkAtom (c (X.prv j)) (c j) j = true) (qMv : Vec) (hqM : BMem (D.qM (c j) j) qMv)
    (hqMl : (D.qM (c j) j).c.length = 64) :
    let h := D.aget j (c (X.prv j)) (c j)
    Iv.mem P (X.sig lnEps (D.θg.h1 c j)) ⟨h.llo, h.sup⟩ := by
  intro h
  set a := c (X.prv j)
  set b := c j
  obtain ⟨hPF, hPR, -, -, -, -, -, -, hsig, hslo⟩ := D.atom_PF hW hL a b j (hV a _) ha qMv hqM hqMl
  obtain ⟨hmd0, hmd, hpk0, hpk, hsup0, hsup, hllo, hllo0, hlm, hbk⟩ := D.atom_scal a b j ha
  have hn2 : Iv.mem P (X.nrm (X.cent (D.kap a b j)) ^ 2) (D.dens a b j h).1 := by
    rw [nrm_sq_dt]; exact bdot_PF_PR hPF hPR
  obtain ⟨bF, bR, -, -⟩ := D.vert_PF hW hL a (X.prv j) (hV _ _)
  have hD1 : ∀ k ∈ Vset j, -((D.dens a b j h).2.1 : ℝ) / 2 ^ P ≤ dt (D.Dir c j k) (X.cent (D.kap a b j)) := by
    intro k hk
    obtain ⟨hj1, hkj, hkj'⟩ := mem_Vset hk
    obtain ⟨kF, kR, -, -⟩ := D.vert_PF hW hL (c k) k (hV _ _)
    have i1 : Iv.mem P (dt (D.pvec (c k) k) (X.cent (D.kap a b j))) (bdot (D.vget (c k) k).pvF h.pkR) := bdot_PF_PR kF hPR
    have i2 : Iv.mem P (dt (D.pvec a (X.prv j)) (X.cent (D.kap a b j))) (bdot (D.vget a ((j : ℕ) - 1)).pvF h.pkR) :=
      bdot_PF_PR bF hPR
    have hm : (bdot (D.vget a ((j : ℕ) - 1)).pvF h.pkR).hi - (bdot (D.vget (c k) k).pvF h.pkR).lo ≤ (D.dens a b j h).2.1 := by
      simp only [dens]
      exact le_lmaxNE_max _ _ (List.mem_map.2 ⟨((c k : ℕ), (k : ℕ)), mem_vset_list j (c k) k (c k).isLt hj1 hkj hkj', rfl⟩)
    unfold Dir; rw [dt_sub_left]
    have : (-((D.dens a b j h).2.1 : ℤ) : ℝ) ≤ (((bdot (D.vget (c k) k).pvF h.pkR).lo - (bdot (D.vget a ((j : ℕ) - 1)).pvF h.pkR).hi : ℤ) : ℝ) := by
      exact_mod_cast (by linarith : -((D.dens a b j h).2.1) ≤ _)
    have hq := two_pow_P_pos
    have e := div_le_div_of_nonneg_right this hq.le
    push_cast at e
    linarith [i1.1, i2.2, sub_div ((bdot (D.vget (c k) k).pvF h.pkR).lo : ℝ) ((bdot (D.vget a ((j : ℕ) - 1)).pvF h.pkR).hi : ℝ) (2 ^ P)]
  have hD2 : ∀ k ∈ Vset j, X.nrm (D.Dir c j k) ^ 2 ≤ ((D.dens a b j h).2.2 : ℝ) / 2 ^ P := by
    intro k hk
    obtain ⟨hj1, hkj, hkj'⟩ := mem_Vset hk
    obtain ⟨kF, kR, -, -⟩ := D.vert_PF hW hL (c k) k (hV _ _)
    have i1 : Iv.mem P (dt (D.pvec (c k) k) (D.pvec (c k) k)) (bdot (D.vget (c k) k).pvF (D.vget (c k) k).pvR) := bdot_PF_PR kF kR
    have i2 : Iv.mem P (dt (D.pvec (c k) k) (D.pvec a (X.prv j))) (bdot (D.vget (c k) k).pvF (D.vget a ((j : ℕ) - 1)).pvR) :=
      bdot_PF_PR kF bR
    have i3 : Iv.mem P (dt (D.pvec a (X.prv j)) (D.pvec a (X.prv j)))
        (bdot (D.vget a ((j : ℕ) - 1)).pvF (D.vget a ((j : ℕ) - 1)).pvR) := bdot_PF_PR bF bR
    have hm : (bdot (D.vget (c k) k).pvF (D.vget (c k) k).pvR).hi - 2 * (bdot (D.vget (c k) k).pvF (D.vget a ((j : ℕ) - 1)).pvR).lo +
        (bdot (D.vget a ((j : ℕ) - 1)).pvF (D.vget a ((j : ℕ) - 1)).pvR).hi ≤ (D.dens a b j h).2.2 := by
      simp only [dens]
      exact le_lmaxNE_max _ _ (List.mem_map.2 ⟨((c k : ℕ), (k : ℕ)), mem_vset_list j (c k) k (c k).isLt hj1 hkj hkj', rfl⟩)
    rw [nrm_sq_dt]
    unfold Dir; rw [dt_sub_left, dt_sub_right, dt_sub_right, dt_comm (D.pvec a (X.prv j)) (D.pvec (c k) k)]
    have hq := two_pow_P_pos
    have e := div_le_div_of_nonneg_right (Int.cast_le.2 hm : ((_ : ℤ) : ℝ) ≤ _) hq.le
    push_cast at e
    rw [lin3] at e
    linarith [i1.2, i2.1, i3.2]
  have hx := D.cent_h1 c j
  have hw : ∀ k ∈ Vset j, 0 ≤ D.θg.toL1W.attn c j k := fun k _ => ProvedX.attn_nonneg _ _ _ _
  have hS := sigx_bounds (Vset j) (D.θg.toL1W.attn c j) (D.Dir c j) (D.kap a b j) (D.θg.h1 c j) hx hw _ (D.lam_nonneg hL c j)
    (D.leak_le hL c j) _ hn2 _ (le_max_left _ _) hD1 _ h.maxd hD2 hmd0 hmd h.pkn hpk0 hpk h.shi hsig.2 h.sup hsup hsup0
    (by rw [hllo] at hllo0; simp only [Llo, dens] at hllo0; exact hllo0)
  rw [hllo]
  simp only [Llo, dens]
  exact hS

/-! ### The read-off query -/

theorem L2Data.atom_qv (hW : D.WOk) (hL : D.L1Ok) (a b : Fin 8) (j : Fin 63) (hv : D.chkVert a (X.prv j) = true)
    (ha : D.chkAtom a b j = true) : BMem (D.qvOf a b j) (D.Qv a b j) ∧ (D.qvOf a b j).ok = true := by
  have hq : D.qM b j = D.qM b j := rfl
  set h := D.aget j a b
  set κ := D.kap a b j
  simp only [chkAtom, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okell, okg⟩, okpk⟩, okqv⟩, okkv⟩, okaq⟩, okak⟩, okwk⟩, okwq⟩, okqm⟩, epkF⟩, epkR⟩, ekv⟩, eqm⟩, ewk⟩, ewq⟩, eaq⟩, eak⟩, hslo⟩, hs1⟩, hs2⟩, hmd0⟩, hmd⟩, hpk0⟩, hpk⟩, hsup0⟩, hsup⟩, hllo⟩, hllo0⟩, hlm⟩, hbk⟩, eqv⟩ := ha
  obtain ⟨l1, l2, l3, l4, l5⟩ := D.lens hW
  obtain ⟨g2ok, mg2⟩ := D.g2_mem hW
  obtain ⟨b2ok, mb2⟩ := D.b2_mem hW
  have hvu : (D.uBox a (X.prv j)).ok = true := by
    simp only [chkVert, Bool.and_eq_true] at hv; exact hv.1.1.1.1.1.1.1.1
  have mv1 : BMem (D.v1Box a (X.prv j)) (D.θg.v1 a (X.prv j)) := by
    rw [v1_eq]; exact matvec_sound _ hvu _ (D.uBox_mem hL a _) _ _ _ l1 (D.ov_cols hW)
  have mkap : BMem (add (D.e0Box b j) (D.v1Box a ((j : ℕ) - 1))) κ :=
    add_sound _ _ (by simp [e0Box]) (by simp [v1Box, matvec, ivBox, l1]) _ _ (D.e0Box_mem b j) mv1
  set C := D.chain a b j h.slo h.shi with hC
  have mpk : BMem C.pk (X.cent κ) := cent_sound _ (by simp [add, e0Box, v1Box, matvec, ivBox, l1]) _ mkap
  have hPF : PF h.pkF (X.cent κ) := ⟨_, epkF, okpk, mpk⟩
  have hPR : PR h.pkR (X.cent κ) := ⟨_, epkR, okpk, mpk⟩
  have hn2 : Iv.mem P (X.nrm (X.cent κ) ^ 2) (bdot h.pkF h.pkR) := by rw [nrm_sq_dt]; exact bdot_PF_PR hPF hPR
  have hshi : 0 ≤ h.shi := by
    rw [hllo] at hllo0
    simp only [Llo, dens] at hllo0
    exact (llo_shi _ _ hllo0).le
  have hsig : Iv.mem P (X.sig lnEps κ) ⟨h.slo, h.shi⟩ := sig_bounds κ _ hn2 _ _ hslo hs1 hs2 hshi
  have hrec := recip_sound h.slo h.shi hslo _ hsig
  have mnb : BMem (emul C.pk (scalBox (recip h.slo h.shi))) (fun e => X.cent κ e * (1 / X.sig lnEps κ)) :=
    emul_sound _ _ (ok_len okpk) (by simp [scalBox]) _ _ mpk (scalBox_sound _ _ hrec)
  have hnbl : (emul C.pk (scalBox (recip h.slo h.shi))).c.length = 64 := by
    simp [emul, scalBox, ok_len okpk]
  have mell : BMem C.ell (D.θg.ell κ) := by
    have m1 := emul_sound _ _ hnbl (ok_len g2ok) _ _ mnb mg2
    have m2 := add_sound _ _ (emul_len hnbl (ok_len g2ok)) (ok_len b2ok) _ _ m1 mb2
    have e : (fun e => X.cent κ e * (1 / X.sig lnEps κ) * D.gv e + D.bv e) = D.θg.ell κ := by
      funext e; rw [ell_eq]; simp only [X.ln0]; ring
    rw [e] at m2; exact m2
  rw [eqv]
  exact ⟨matvec_sound _ okell _ mell _ _ _ l2 (D.q_cols hW), okqv⟩

end

theorem sum_range_mul (m n : ℕ) (f : ℕ → ℝ) : ∑ x ∈ range (m * n), f x = ∑ a ∈ range m, ∑ b ∈ range n, f (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem bsum_sound {ι : Type*} (l : List ι) (F : ι → Bx) (f : ι → Vec) (hF : ∀ x ∈ l, BMem (F x) (f x) ∧ (F x).c.length = 64) :
    BMem (bsum (l.map F)) (fun e => (l.map fun x => f x e).sum) ∧ (bsum (l.map F)).c.length = 64 := by
  have key : ∀ (acc : Bx) (va : Vec), BMem acc va → acc.c.length = 64 →
      BMem ((l.map F).foldl add acc) (fun e => va e + (l.map fun x => f x e).sum) ∧ ((l.map F).foldl add acc).c.length = 64 := by
    induction l with
    | nil => intro acc va h hl; simpa using ⟨h, hl⟩
    | cons x xs ih =>
      intro acc va h hl
      obtain ⟨hx, hxl⟩ := hF x (by simp)
      have m := add_sound _ _ hl hxl _ _ h hx
      have ml : (add acc (F x)).c.length = 64 := by
        show (List.zipWith _ acc.c (F x).c).length = 64; rw [List.length_zipWith, hl, hxl, min_self]
      obtain ⟨r1, r2⟩ := ih (fun y hy => hF y (by simp [hy])) _ _ m ml
      refine ⟨?_, r2⟩
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      convert r1 using 2 with e; ring
  have h0 : BMem (⟨List.replicate 64 0, 0⟩ : Bx) (fun _ => 0) := by
    intro e; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt e.isLt]; simp
  obtain ⟨r1, r2⟩ := key _ _ h0 (by simp)
  have e : (fun e => (0 : ℝ) + (l.map fun x => f x e).sum) = fun e => (l.map fun x => f x e).sum := by funext e; ring
  rw [e] at r1
  exact ⟨r1, r2⟩

theorem bscale_sound (b : Bx) (k : ℤ) (hk : 0 ≤ k) (x : Vec) (h : BMem b x) (hl : b.c.length = 64) :
    BMem (bscale k b) (fun e => (k : ℝ) * x e) := by
  intro e
  have he : (e : ℕ) < b.c.length := by rw [hl]; exact e.isLt
  simp only [bscale]
  rw [getD_map_lt _ _ _ 0 _ he]
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have := mul_le_mul_of_nonneg_left (h e) hk'
  push_cast
  rw [show (k : ℝ) * x e - (k : ℝ) * (b.c.getD e 0 : ℝ) / 2 ^ P = k * (x e - (b.c.getD e 0 : ℝ) / 2 ^ P) by ring, abs_mul,
    abs_of_nonneg hk', mul_div_assoc]
  exact this

theorem list_sum_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := Real.ext_cauchy rfl

theorem sqrt64 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
  rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

section
variable (D : L2Data)

def L2Data.f8 (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩
theorem L2Data.f8_of_lt (n : ℕ) (h : n < 8) : f8 n = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
def L2Data.f63 (n : ℕ) : Fin 63 := ⟨n % 63, Nat.mod_lt _ (by norm_num)⟩
theorem L2Data.f63_of_lt (n : ℕ) (h : n < 63) : f63 n = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

theorem L2Data.Q2_eq (a b : Fin 8) (i : Fin 63) : D.θg.Q2 a b i = D.Qv a b i := by
  funext f
  simp only [X.L2W.Q2, Qv, mv, vm, Mq, kap, sqrt64, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Per-token sum of the read-off query grid. -/
noncomputable def L2Data.Sb (b : ℕ) : Vec := fun f => ∑ n ∈ range 504, D.Qv (f8 (n / 63)) (f8 b) (f63 (n % 63)) f

theorem L2Data.Sb_eq (b : Fin 8) (f : Fin 64) : D.Sb b f = ∑ a : Fin 8, ∑ i : Fin 63, D.Qv a b i f := by
  simp only [Sb]
  rw [show (504 : ℕ) = 8 * 63 from rfl, sum_range_mul, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.1 ha
  rw [dif_pos ha', Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [dif_pos hi', show f8 ((a * 63 + i) / 63) = ⟨a, ha'⟩ from Fin.ext (by simp only [f8]; omega),
    show f63 ((a * 63 + i) % 63) = ⟨i, hi'⟩ from Fin.ext (by simp only [f63]; omega), show f8 b = b from Fin.ext (by simp [f8])]

/-- All atom and vertex checks. -/
def L2Data.AOk : Prop := (∀ (t : Fin 8) (k : Fin 63), D.chkVert t k = true) ∧ ∀ (a b : Fin 8) (j : Fin 63), D.chkAtom a b j = true

theorem L2Data.qvOf_nat (hW : D.WOk) (hL : D.L1Ok) (hA : D.AOk) (a b j : ℕ) (ha : a < 8) (hb : b < 8) (hj : j < 63) :
    BMem (D.qvOf a b j) (D.Qv ⟨a, ha⟩ ⟨b, hb⟩ ⟨j, hj⟩) ∧ (D.qvOf a b j).c.length = 64 := by
  obtain ⟨m, ok⟩ := D.atom_qv hW hL ⟨a, ha⟩ ⟨b, hb⟩ ⟨j, hj⟩ (hA.1 _ _) (hA.2 _ _ _)
  exact ⟨m, ok_len ok⟩

theorem L2Data.qM_mem (hW : D.WOk) (hL : D.L1Ok) (hA : D.AOk) (hQ : D.chkQM = true) (b : Fin 8) (i : Fin 63) :
    BMem (D.qM b i) (fun f => D.θg.qtok b f + D.θg.qpos i f) ∧ (D.qM b i).c.length = 64 := by
  simp only [chkQM, Bool.and_eq_true, decide_eq_true_eq] at hQ
  obtain ⟨hp, ht⟩ := hQ
  -- positions
  have hpos : BMem (D.qpos.getD i ⟨[], 0⟩) (D.θg.qpos i) ∧ (D.qpos.getD i ⟨[], 0⟩).c.length = 64 := by
    rw [hp, getD_map_lt _ _ _ 0 _ (by simp)]
    have hr : (List.range 63).getD i 0 = i := by simp
    rw [hr]
    obtain ⟨m, ml⟩ := bsum_sound (List.range 64) (fun n => D.qvOf (n / 8) (n % 8) i)
      (fun n => D.Qv (f8 (n / 8)) (f8 (n % 8)) i) (fun n hn => by
        have hn' : n < 64 := List.mem_range.1 hn
        obtain ⟨m, ml⟩ := D.qvOf_nat hW hL hA (n / 8) (n % 8) i (by omega) (by omega) i.isLt
        rw [f8_of_lt (n / 8) (by omega), f8_of_lt (n % 8) (by omega)]; exact ⟨m, ml⟩)
    refine ⟨?_, by simp only [divN, List.length_map]; exact ml⟩
    have := divN_sound _ ml 64 (by norm_num) _ m
    convert this using 2 with f
    rw [list_sum_range, sum_range_mul 8 8]
    simp only [X.L2W.qpos, Q2_eq]
    rw [Finset.sum_fin_eq_sum_range]
    have hn : (∑ a ∈ range 8, if h : a < 8 then ∑ x, D.Qv ⟨a, h⟩ x i f else 0) =
        ∑ a ∈ range 8, ∑ b ∈ range 8, D.Qv (f8 ((a * 8 + b) / 8)) (f8 ((a * 8 + b) % 8)) i f := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [dif_pos ha', Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_range.1 hb
      rw [dif_pos hb', show f8 ((a * 8 + b) / 8) = ⟨a, ha'⟩ from Fin.ext (by simp only [f8]; omega),
        show f8 ((a * 8 + b) % 8) = ⟨b, hb'⟩ from Fin.ext (by simp only [f8]; omega)]
    rw [hn]; push_cast; ring
  -- tokens
  have htb : ∀ b' < 8, BMem (bsum ((List.range 504).map fun n => D.qvOf (n / 63) b' (n % 63))) (D.Sb b') ∧
      (bsum ((List.range 504).map fun n => D.qvOf (n / 63) b' (n % 63))).c.length = 64 := by
    intro b' hb'
    obtain ⟨m, ml⟩ := bsum_sound (List.range 504) (fun n => D.qvOf (n / 63) b' (n % 63))
      (fun n => D.Qv (f8 (n / 63)) (f8 b') (f63 (n % 63))) (fun n hn => by
        have hn' : n < 504 := List.mem_range.1 hn
        obtain ⟨m, ml⟩ := D.qvOf_nat hW hL hA (n / 63) b' (n % 63) (by omega) hb' (by omega)
        rw [f8_of_lt (n / 63) (by omega), f8_of_lt b' hb', f63_of_lt (n % 63) (by omega)]; exact ⟨m, ml⟩)
    refine ⟨?_, ml⟩
    convert m using 2 with f
    rw [list_sum_range]; rfl
  obtain ⟨mtot, mtotl⟩ := bsum_sound (List.range 8) (fun b' => bsum ((List.range 504).map fun n => D.qvOf (n / 63) b' (n % 63)))
    D.Sb (fun b' hb' => htb b' (List.mem_range.1 hb'))
  have htok : BMem (D.qtok.getD b ⟨[], 0⟩) (D.θg.qtok b) ∧ (D.qtok.getD b ⟨[], 0⟩).c.length = 64 := by
    have hr : (List.range 8).getD b 0 = b := by simp
    rw [ht, getD_map_lt _ _ _ ⟨[], 0⟩ _ (by simp), getD_map_lt _ _ _ 0 _ (by simp), hr]
    obtain ⟨mb, mbl⟩ := htb b b.isLt
    have m1 := bscale_sound _ 8 (by norm_num) _ mb mbl
    have m1l : (bscale 8 (bsum ((List.range 504).map fun n => D.qvOf (n / 63) b (n % 63)))).c.length = 64 := by
      simp only [bscale, List.length_map]; exact mbl
    have m2 := sub_sound _ _ m1l mtotl _ _ m1 mtot
    have m2l : (sub (bscale 8 (bsum ((List.range 504).map fun n => D.qvOf (n / 63) b (n % 63))))
        (bsum ((List.range 8).map ((fun b' => bsum ((List.range 504).map fun n => D.qvOf (n / 63) b' (n % 63))))))).c.length = 64 := by
      exact sub_len m1l mtotl
    refine ⟨?_, by simp only [divN, List.length_map]; exact m2l⟩
    have := divN_sound _ m2l 4032 (by norm_num) _ m2
    convert this using 2 with f
    rw [list_sum_range, D.Sb_eq b f]
    simp only [X.L2W.qtok, Q2_eq]
    have hS : ∑ i ∈ range 8, D.Sb i f = ∑ a : Fin 8, ∑ b' : Fin 8, ∑ i : Fin 63, D.Qv a b' i f := by
      rw [Finset.sum_range (fun i => D.Sb i f)]
      simp only [Sb_eq]
      exact Finset.sum_comm
    rw [hS]; push_cast; ring
  refine ⟨add_sound _ _ htok.2 hpos.2 _ _ htok.1 hpos.1, ?_⟩
  show (List.zipWith _ _ _).length = 64
  rw [List.length_zipWith, htok.2, hpos.2, min_self]

end

/-! ### Summary hints -/

theorem tab_red (F : ℕ → ℕ → ℤ) (p : ℕ) (hp1 : 1 ≤ p) (hp : p < 63) (t k : ℕ) (ht : t < 8) (hk : k ≤ p) (hk' : k ≠ p - 1) :
    (redL (colMin ((List.range 8).map fun t => (List.range 63).map fun k => F t k))).getD p 0 ≤ F t k ∧
    F t k ≤ (redH (colMax ((List.range 8).map fun t => (List.range 63).map fun k => F t k))).getD p 0 := by
  obtain ⟨l1, l2, h⟩ := tab_spec F
  obtain ⟨h1, h2⟩ := h t ht k (by omega)
  exact ⟨(redL_le _ l2 p k hp1 hp hk hk').trans h1, h2.trans (redH_ge _ l1 p k hp1 hp hk hk')⟩

theorem diff_iv {x y : ℝ} {I J : Iv} (hx : Iv.mem P x I) (hy : Iv.mem P y J) (L H : ℤ) (hL : L ≤ I.lo) (hH : I.hi ≤ H) :
    ((L - J.hi : ℤ) : ℝ) / 2 ^ P ≤ x - y ∧ x - y ≤ ((H - J.lo : ℤ) : ℝ) / 2 ^ P := by
  have hq := two_pow_P_pos
  have a1 := div_le_div_of_nonneg_right (Int.cast_le.2 hL : (L : ℝ) ≤ I.lo) hq.le
  have a2 := div_le_div_of_nonneg_right (Int.cast_le.2 hH : (I.hi : ℝ) ≤ H) hq.le
  obtain ⟨x1, x2⟩ := hx; obtain ⟨y1, y2⟩ := hy
  push_cast; rw [sub_div, sub_div]
  constructor <;> linarith

theorem Bf_sub_l (g : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (u u' w : Vec) :
    Bf g Mq Mk (fun e => u e - u' e) w = Bf g Mq Mk u w - Bf g Mq Mk u' w := by
  simp only [Bf, dt, mv, hd, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem Bf_sub_r (g : Vec) (Mq Mk : Fin 64 → Fin 64 → ℝ) (u w w' : Vec) :
    Bf g Mq Mk u (fun e => w e - w' e) = Bf g Mq Mk u w - Bf g Mq Mk u w' := by
  simp only [Bf, dt, mv, hd, mul_sub, sub_mul, Finset.sum_sub_distrib]

section
variable (D : L2Data)

/-- Every check of the certificate. -/
def L2Data.Ok (N : ℕ) : Prop := D.WOk ∧ D.L1Ok ∧ D.AOk ∧ D.chkQM = true ∧ (∀ t < 8, ∀ k < 63, D.chkVS t k = true) ∧
  (∀ i, 1 ≤ i → i ≤ N → D.chkRS i = true) ∧ (∀ j ≤ N, ∀ a < 8, ∀ b < 8, D.chkAS j a b = true)

end

section
variable (D : L2Data)

theorem L2Data.snet_eq (c : Fin 63 → Fin 8) (i j : Fin 63) :
    D.θg.snet c i j = dt (mv (D.θg.ell (D.θg.h1 c i)) D.Mq) (mv (D.θg.ell (D.θg.h1 c j)) D.Mk) := by
  simp only [X.L2W.snet, X.L2W.bil, sqrt64, dt, mv, vm, Mq, Mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [mul_div_assoc', ← Finset.sum_div]; ring

theorem L2Data.sM_eq (c : Fin 63 → Fin 8) (i j : Fin 63) :
    D.θg.sM c i j = dt (fun f => D.θg.qtok (c i) f + D.θg.qpos i f) (D.Kv (c (X.prv j)) (c j) j) := by
  simp only [X.L2W.sM, X.L2W.K2, dt, Kv, mv, vm, Mk, kap]

/-- The score gap, expanded along the context directions (the expression `pairIv_sound` encloses). -/
theorem L2Data.gap_eq (c : Fin 63 → Fin 8) (i j : Fin 63) :
    let a := c (X.prv i); let b := c i; let a' := c (X.prv j); let b' := c j
    let qMv : Vec := fun f => D.θg.qtok b f + D.θg.qpos i f
    let Qv := D.Qv a b i; let Kv := D.Kv a' b' j
    let Pq := X.cent (D.kap a b i); let Pk := X.cent (D.kap a' b' j)
    let sq := X.sig lnEps (D.θg.h1 c i); let sk := X.sig lnEps (D.θg.h1 c j)
    let sκq := X.sig lnEps (D.kap a b i); let sκk := X.sig lnEps (D.kap a' b' j)
    let Vq := Vset i; let Vk := Vset j
    let wq := D.θg.toL1W.attn c i; let wk := D.θg.toL1W.attn c j
    let Dq := D.Dir c i; let Dk := D.Dir c j
    let g := D.gv; let Mq := D.Mq; let Mk := D.Mk
    D.θg.snet c i j - D.θg.sM c i j =
      dt (fun f => Qv f - qMv f) Kv +
      ((dt (wvec g Mk Qv) Pk + ∑ w ∈ Vk, wk w * dt (wvec g Mk Qv) (Dk w)) / sk - dt (wvec g Mk Qv) Pk * (1 / sκk)) +
      ((dt Pq (wvec g Mq Kv) + ∑ v ∈ Vq, wq v * dt (Dq v) (wvec g Mq Kv)) / sq - dt Pq (wvec g Mq Kv) * (1 / sκq)) +
      ((∑ v ∈ Vq, ∑ w ∈ Vk, wq v * wk w * Bf g Mq Mk (Dq v) (Dk w)) * ((1 / sq) * (1 / sk)) +
       (∑ v ∈ Vq, wq v * Bf g Mq Mk (Dq v) Pk) * (1 / sq) * (1 / sk - 1 / sκk) +
       (∑ w ∈ Vk, wk w * Bf g Mq Mk Pq (Dk w)) * (1 / sk) * (1 / sq - 1 / sκq) +
       (1 / sq - 1 / sκq) * (1 / sk - 1 / sκk) * Bf g Mq Mk Pq Pk) := by
  intro a b a' b' qMv Qv Kv Pq Pk sq sk sκq sκk Vq Vk wq wk Dq Dk g Mq Mk
  rw [snet_eq, sM_eq]
  have hg := gap_decomp D.gv D.bv D.Mq D.Mk (D.kap a b i) (D.θg.h1 c i) (D.kap a' b' j) (D.θg.h1 c j) qMv
  simp only at hg
  refine hg.trans ?_
  have zq := ln_diff (D.kap a b i) (D.θg.h1 c i) _ (D.cent_h1 c i)
  have zk := ln_diff (D.kap a' b' j) (D.θg.h1 c j) _ (D.cent_h1 c j)
  rw [zq, zk, Bf_expand]
  rw [dt_add_right, dt_smul_right, dt_smul_right, dt_fsum_right, dt_add_left, dt_smul_left, dt_smul_left, dt_fsum_left]
  have hQ : mv (fun e => D.gv e * X.ln0 lnEps (D.kap a b i) e + D.bv e) D.Mq = Qv := rfl
  have hK : mv (fun e => D.gv e * X.ln0 lnEps (D.kap a' b' j) e + D.bv e) D.Mk = Kv := rfl
  rw [hQ, hK]
  ring
end

theorem quad_iv {x1 x2 x3 x4 : ℝ} {I1 I2 I3 I4 : Iv} (h1 : Iv.mem P x1 I1) (h2 : Iv.mem P x2 I2) (h3 : Iv.mem P x3 I3)
    (h4 : Iv.mem P x4 I4) (A B C AH BH CH : ℤ) (hA : A ≤ I1.lo) (hB : B ≤ -I2.hi) (hC : C ≤ -I3.hi) (hAH : I1.hi ≤ AH)
    (hBH : -I2.lo ≤ BH) (hCH : -I3.lo ≤ CH) :
    ((A + B + C + I4.lo : ℤ) : ℝ) / 2 ^ P ≤ x1 - x2 - x3 + x4 ∧ x1 - x2 - x3 + x4 ≤ ((AH + BH + CH + I4.hi : ℤ) : ℝ) / 2 ^ P := by
  have hq := two_pow_P_pos
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2; obtain ⟨c1, c2⟩ := h3; obtain ⟨d1, d2⟩ := h4
  have e1 : ((A + B + C + I4.lo : ℤ) : ℝ) / 2 ^ P ≤ ((I1.lo + -I2.hi + -I3.hi + I4.lo : ℤ) : ℝ) / 2 ^ P :=
    div_le_div_of_nonneg_right (Int.cast_le.2 (by omega)) hq.le
  have e2 : ((I1.hi + -I2.lo + -I3.lo + I4.hi : ℤ) : ℝ) / 2 ^ P ≤ ((AH + BH + CH + I4.hi : ℤ) : ℝ) / 2 ^ P :=
    div_le_div_of_nonneg_right (Int.cast_le.2 (by omega)) hq.le
  push_cast at e1 e2
  simp only [add_div, neg_div] at e1 e2
  push_cast; simp only [add_div]
  constructor <;> linarith

section
variable (D : L2Data)

theorem L2Data.pair_sound {N : ℕ} (hN : N ≤ 56) (hO : D.Ok N) (c : Fin 63 → Fin 8) (i j : Fin 63) (hi1 : 1 ≤ (i : ℕ)) (hi : (i : ℕ) ≤ N)
    (hji : j ≤ i) :
    Iv.mem P (D.θg.snet c i j - D.θg.sM c i j) (D.pairAt i (c (X.prv i)) (c i) j (c (X.prv j)) (c j)) := by
  obtain ⟨hW, hL, hA, hQM, hVS, hRS, hAS⟩ := hO
  have hji' : (j : ℕ) ≤ i := hji
  set a := c (X.prv i) with ha_def
  set b := c i with hb_def
  set a' := c (X.prv j) with ha'_def
  set b' := c j with hb'_def
  obtain ⟨hqM, hqMl⟩ := D.qM_mem hW hL hA hQM b i
  obtain ⟨hqM', hqMl'⟩ := D.qM_mem hW hL hA hQM b' j
  obtain ⟨qpkF, qpkR, qkv, qqm, qwk, qwq, qaq, qak, qsig, qslo⟩ := D.atom_PF hW hL a b i (hA.1 _ _) (hA.2 _ _ _) _ hqM hqMl
  obtain ⟨kpkF, kpkR, kkv, kqm, kwk, kwq, kaq, kak, ksig, kslo⟩ := D.atom_PF hW hL a' b' j (hA.1 _ _) (hA.2 _ _ _) _ hqM' hqMl'
  obtain ⟨-, -, -, -, -, -, -, hqll, hqlm, -⟩ := D.atom_scal a b i (hA.2 _ _ _)
  obtain ⟨-, -, -, -, -, -, -, hkll, hklm, -⟩ := D.atom_scal a' b' j (hA.2 _ _ _)
  have sq := D.sig_h1 hW hL hA.1 c i (hA.2 _ _ _) _ hqM hqMl
  have sk := D.sig_h1 hW hL hA.1 c j (hA.2 _ _ _) _ hqM' hqMl'
  have lq := D.leak_le hL c i
  have lk := D.leak_le hL c j
  rw [← hqlm] at lq; rw [← hklm] at lk
  have lq0 := D.lam_nonneg hL c i; have lk0 := D.lam_nonneg hL c j
  rw [← hqlm] at lq0; rw [← hklm] at lk0
  rw [D.gap_eq c i j]
  unfold pairAt
  refine pairIv_sound (j : ℕ) _ _ _ _ _ _ _ _ _ _ D.gv D.Mq D.Mk _ _ _ _ _ (Vset i) (Vset j) _ _ (D.Dir c i) (D.Dir c j) _ _ _ _
    (fun h0 => Vset_zero j h0) (bdot_PF_PR qqm kkv) (bdot_PF_PR qwk kpkR) (bdot_PF_PR qpkF kwq) (bdot_PF_PR qaq kak)
    ?hK ?hQ ?hX1 ?hX2 ?hX3 (fun v _ => ProvedX.attn_nonneg _ _ _ _) lq lq0 (fun w _ => ProvedX.attn_nonneg _ _ _ _) lk lk0
    sq hqll sk hkll qsig qslo ksig kslo
  case hK =>
    intro hj0 w hw
    obtain ⟨hj1, hwj, hwj'⟩ := mem_Vset hw
    have hj56 : (j : ℕ) ≤ 56 := by omega
    rw [show D.asget i a b = D.asOf i a b from of_decide_eq_true (hAS i hi a a.isLt b b.isLt)]
    have i1 := bdot_PF_PR qwk (D.vert_PF hW hL (c w) w (hA.1 _ _)).2.1
    have i2 := bdot_PF_PR qwk (D.vert_PF hW hL a' (X.prv j) (hA.1 _ _)).2.1
    have d := diff_iv i1 i2 _ _ (tab_red (fun t k => (bdot (D.aget i a b).wk (D.vget t k).pvR).lo) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj').1 (tab_red (fun t k => (bdot (D.aget i a b).wk (D.vget t k).pvR).hi) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj').2
    unfold Dir; rw [dt_sub_right]
    exact d
  case hQ =>
    intro v hv
    obtain ⟨hi1', hvi, hvi'⟩ := mem_Vset hv
    rw [show D.asget j a' b' = D.asOf j a' b' from of_decide_eq_true (hAS j (by omega) a' a'.isLt b' b'.isLt)]
    have i1 := bdot_PF_PR (D.vert_PF hW hL (c v) v (hA.1 _ _)).1 kwq
    have i2 := bdot_PF_PR (D.vert_PF hW hL a (X.prv i) (hA.1 _ _)).1 kwq
    have d := diff_iv i1 i2 _ _ (tab_red (fun t k => (bdot (D.vget t k).pvF (D.aget j a' b').wq).lo) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi').1 (tab_red (fun t k => (bdot (D.vget t k).pvF (D.aget j a' b').wq).hi) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi').2
    unfold Dir; rw [dt_sub_left]
    exact d
  case hX2 =>
    intro v hv
    obtain ⟨hi1', hvi, hvi'⟩ := mem_Vset hv
    rw [show D.asget j a' b' = D.asOf j a' b' from of_decide_eq_true (hAS j (by omega) a' a'.isLt b' b'.isLt)]
    have i1 := bdot_PF_PR (D.vert_PF hW hL (c v) v (hA.1 _ _)).2.2.1 kak
    have i2 := bdot_PF_PR (D.vert_PF hW hL a (X.prv i) (hA.1 _ _)).2.2.1 kak
    have d := diff_iv i1 i2 _ _ (tab_red (fun t k => (bdot (D.vget t k).aqv (D.aget j a' b').ak).lo) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi').1 (tab_red (fun t k => (bdot (D.vget t k).aqv (D.aget j a' b').ak).hi) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi').2
    unfold Dir; rw [Bf_sub_l]
    exact d
  case hX3 =>
    intro hj0 w hw
    obtain ⟨hj1, hwj, hwj'⟩ := mem_Vset hw
    rw [show D.asget i a b = D.asOf i a b from of_decide_eq_true (hAS i hi a a.isLt b b.isLt)]
    have i1 := bdot_PF_PR qaq (D.vert_PF hW hL (c w) w (hA.1 _ _)).2.2.2
    have i2 := bdot_PF_PR qaq (D.vert_PF hW hL a' (X.prv j) (hA.1 _ _)).2.2.2
    have d := diff_iv i1 i2 _ _ (tab_red (fun t k => (bdot (D.aget i a b).aq (D.vget t k).akv).lo) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj').1 (tab_red (fun t k => (bdot (D.aget i a b).aq (D.vget t k).akv).hi) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj').2
    unfold Dir; rw [Bf_sub_r]
    exact d
  case hX1 =>
    intro hj0 v hv w hw
    obtain ⟨hi1', hvi, hvi'⟩ := mem_Vset hv
    obtain ⟨hj1, hwj, hwj'⟩ := mem_Vset hw
    have vsw : D.vsget (c w) w = D.vsOf (c w) w := of_decide_eq_true (hVS _ (c w).isLt _ w.isLt)
    rw [show D.rsget i = D.rsOf i from of_decide_eq_true (hRS i hi1 hi),
      show D.vsget a' ((j : ℕ) - 1) = D.vsOf a' ((j : ℕ) - 1) from of_decide_eq_true (hVS _ a'.isLt _ (by omega)),
      show D.vsget a ((i : ℕ) - 1) = D.vsOf a ((i : ℕ) - 1) from of_decide_eq_true (hVS _ a.isLt _ (by omega))]
    obtain ⟨vF, -, vaq, -⟩ := D.vert_PF hW hL (c v) v (hA.1 _ _)
    obtain ⟨-, -, -, wak⟩ := D.vert_PF hW hL (c w) w (hA.1 _ _)
    obtain ⟨-, -, bqaq, -⟩ := D.vert_PF hW hL a (X.prv i) (hA.1 _ _)
    obtain ⟨-, -, -, bkak⟩ := D.vert_PF hW hL a' (X.prv j) (hA.1 _ _)
    have i1 := bdot_PF_PR vaq wak
    have i2 := bdot_PF_PR vaq bkak
    have i3 := bdot_PF_PR bqaq wak
    have i4 := bdot_PF_PR bqaq bkak
    -- row hint m1 (through the vertex hint of (c w, w))
    have r1 := tab_red (fun t k => (D.vsget t k).cL.getD i 0) j hj1 (by omega) (c w) w (c w).isLt hwj hwj'
    have r1h := tab_red (fun t k => (D.vsget t k).cH.getD i 0) j hj1 (by omega) (c w) w (c w).isLt hwj hwj'
    simp only [vsw] at r1 r1h
    have s1 := tab_red (fun t k => (bdot (D.vget t k).aqv (D.vget (c w) w).akv).lo) i hi1' (by omega) (c v) v (c v).isLt hvi hvi'
    have s1h := tab_red (fun t k => (bdot (D.vget t k).aqv (D.vget (c w) w).akv).hi) i hi1' (by omega) (c v) v (c v).isLt hvi hvi'
    have s2 := tab_red (fun t k => (bdot (D.vget t k).aqv (D.vget a' ((j : ℕ) - 1)).akv).hi) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi'
    have s2l := tab_red (fun t k => (bdot (D.vget t k).aqv (D.vget a' ((j : ℕ) - 1)).akv).lo) i hi1' (by omega) (c v) v
      (c v).isLt hvi hvi'
    have s3 := tab_red (fun t k => (bdot (D.vget a ((i : ℕ) - 1)).aqv (D.vget t k).akv).hi) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj'
    have s3l := tab_red (fun t k => (bdot (D.vget a ((i : ℕ) - 1)).aqv (D.vget t k).akv).lo) j hj1 (by omega) (c w) w
      (c w).isLt hwj hwj'
    have q := quad_iv i1 i2 i3 i4 _ _ _ _ _ _ (r1.1.trans s1.1) (neg_le_neg s2.2) (neg_le_neg s3.2) (s1h.2.trans r1h.2)
      (neg_le_neg s2l.1) (neg_le_neg s3l.1)
    unfold Dir; rw [Bf_sub_l, Bf_sub_r, Bf_sub_r]
    rw [show ∀ x1 x2 x3 x4 : ℝ, x1 - x2 - (x3 - x4) = x1 - x2 - x3 + x4 from fun _ _ _ _ => by ring]
    exact q

end

section
variable (D : L2Data)

/-- All row checks (every query position `1 ≤ i ≤ N`, every query atom, every key `j ≤ i`). -/
def L2Data.RowOk (N : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ N → ∀ n < 64, D.chkQ i (n / 8) (n % 8) 0 (i + 1) = true

theorem L2Data.abs_le_of_iv {x : ℝ} {I : Iv} (h : Iv.mem P x I) (B : ℤ) (hB : max (-I.lo) I.hi ≤ 64 * B) :
    |x| ≤ (B : ℝ) / 2 ^ 20 := by
  obtain ⟨h1, h2⟩ := h
  have hq := two_pow_P_pos
  have e1 : (-I.lo : ℤ) ≤ 64 * B := (le_max_left _ _).trans hB
  have e2 : (I.hi : ℤ) ≤ 64 * B := (le_max_right _ _).trans hB
  have f1 : ((-I.lo : ℤ) : ℝ) ≤ ((64 * B : ℤ) : ℝ) := Int.cast_le.2 e1
  have f2 : ((I.hi : ℤ) : ℝ) ≤ ((64 * B : ℤ) : ℝ) := Int.cast_le.2 e2
  push_cast at f1 f2
  have hP : (2 : ℝ) ^ P = 64 * 2 ^ 20 := by rw [P_eq]; norm_num
  rw [hP] at h1 h2
  rw [abs_le]; constructor
  · have : (I.lo : ℝ) / (64 * 2 ^ 20) ≥ -(64 * (B : ℝ)) / (64 * 2 ^ 20) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : -(64 * (B : ℝ)) / (64 * 2 ^ 20) = -((B : ℝ) / 2 ^ 20) := by field_simp
    linarith
  · have : (I.hi : ℝ) / (64 * 2 ^ 20) ≤ (64 * (B : ℝ)) / (64 * 2 ^ 20) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : (64 * (B : ℝ)) / (64 * 2 ^ 20) = (B : ℝ) / 2 ^ 20 := by field_simp
    linarith

/-- The generic L2-B theorem: every check of the certificate implies the statement. -/
theorem L2Data.l2b_sound {N : ℕ} (hN : N ≤ 56) (hO : D.Ok N) (hR : D.RowOk N) :
    X.L2Stmt D.θg D.l1.lam (fun i j bi bj m => D.dhatAt i j ((bi * 5 + bj) * 2 + if m then 1 else 0)) N := by
  intro c i j hi1 hi hji
  have hji' : (j : ℕ) ≤ i := hji
  have hP := D.pair_sound hN hO c i j hi1 hi hji
  set a := c (X.prv i); set b := c i; set a' := c (X.prv j); set b' := c j
  have hrow := hR i hi1 hi (a * 8 + b) (by omega)
  rw [show ((a : ℕ) * 8 + b) / 8 = a by omega, show ((a : ℕ) * 8 + b) % 8 = b by omega] at hrow
  simp only [chkQ, List.all_eq_true, List.drop_zero, min_self, List.mem_range, decide_eq_true_eq] at hrow
  have hk : ((a' : ℕ), (b' : ℕ)) ∈ keysAt j := by
    unfold keysAt
    split_ifs with hj0
    · have : a' = b' := by
        show c (X.prv j) = c j; congr 1; ext; simp only [X.prv]; omega
      rw [this]; exact List.mem_map.2 ⟨b', List.mem_range.2 b'.isLt, rfl⟩
    · exact List.mem_map.2 ⟨a' * 8 + b', List.mem_range.2 (by omega), by simp only [Prod.mk.injEq]; omega⟩
  have hc := hrow j (by omega) _ hk
  simp only at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, hbq⟩ := D.atom_scal a b i (hO.2.2.1.2 _ _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, hbk⟩ := D.atom_scal a' b' j (hO.2.2.1.2 _ _ _)
  rw [hbq, hbk] at hc
  simp only [fin8, fin63] at hc
  refine abs_le_of_iv hP _ ?_
  convert hc using 3
  congr 1
  by_cases h1 : 1 ≤ (j : ℕ) <;> by_cases h2 : a' = b <;> simp [h1, h2, Fin.val_eq_val]

end

/-! ### Splitting the checks into kernel-sized pieces -/

theorem chkQ_of (D : L2Data) (i a b : ℕ) (h : ∀ j ≤ i, D.chkQ i a b j (j + 1) = true) : D.chkQ i a b 0 (i + 1) = true := by
  unfold L2Data.chkQ at h ⊢
  simp only [List.drop_zero, min_self, List.all_eq_true, List.mem_range] at h ⊢
  intro j hj
  have hj' := h j (by omega)
  rw [show min (j + 1) (i + 1) = j + 1 by omega] at hj'
  exact hj' j (by simp [List.range_succ])

theorem chunk {m C : ℕ} {p : ℕ → Bool} (hm : 0 < m) (h : ∀ c < C, (List.range m).all (fun n => p (m * c + n)) = true) :
    ∀ k < m * C, p k = true := by
  intro k hk
  have hc : k / m < C := by rw [Nat.div_lt_iff_lt_mul hm]; linarith [Nat.mul_comm m C]
  have := List.all_eq_true.1 (h (k / m) hc) (k % m) (List.mem_range.2 (Nat.mod_lt _ hm))
  rwa [Nat.div_add_mod] at this

/-- `chkQM` from per-position and per-token pieces (kernel-sized; L2B_DESIGN addendum I). -/
theorem chkQM_of (D : L2Data) (TB : List Bx) (hTB : TB.length = 8) (hql : D.qpos.length = 63)
    (hpos : ∀ i < 63, D.qpos.getD i ⟨[], 0⟩ = divN (L2Data.bsum ((List.range 64).map fun n => D.qvOf (n / 8) (n % 8) i)) 64)
    (htb : ∀ b < 8, L2Data.bsum ((List.range 504).map fun n => D.qvOf (n / 63) b (n % 63)) = TB.getD b ⟨[], 0⟩)
    (htok : D.qtok = TB.map fun x => divN (sub (L2Data.bscale 8 x) (L2Data.bsum TB)) 4032) : D.chkQM = true := by
  unfold L2Data.chkQM
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hT : ((List.range 8).map fun b => L2Data.bsum ((List.range 504).map fun n => D.qvOf (n / 63) b (n % 63))) = TB := by
    apply List.ext_getElem (by simp [hTB])
    intro b h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, htb b h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨?_, by rw [hT]; exact htok⟩
  apply List.ext_getElem (by simp [hql])
  intro i h1 h2
  rw [hql] at h1
  rw [List.getElem_map, List.getElem_range, ← hpos i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

end FiveAxioms.X.L2B
