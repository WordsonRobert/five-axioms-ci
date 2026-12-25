import FiveAxioms.FC.HSem
import Mathlib.Data.Matrix.Basic

/-! # FC6: integer list matrices and their real meaning

Row-major `List (List ℤ)` matrices at scale `2^-s`, with product (`mmT A BT`, `BT` holding the columns of the right
factor), transpose, row and column scaling and shifted difference; each operation's real meaning is the corresponding
`Matrix` operation (`toM_*`). Used to identify the tail matrices of the Gram certificates with their θ formulas. -/

open Finset Matrix

namespace FiveAxioms.FC.Tab

/-- Shape: `m` rows of length `n`. -/
def shp (m n : ℕ) (L : List (List ℤ)) : Prop := L.length = m ∧ ∀ i : Fin m, (L.getD i.val []).length = n

noncomputable def toM (m n : ℕ) (L : List (List ℤ)) (s : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (((L.getD i.val []).getD j.val 0 : ℤ) : ℝ) / 2 ^ s

def mmT (A BT : List (List ℤ)) : List (List ℤ) := A.map fun r => BT.map fun c => dotL r c
def trL (n : ℕ) (M : List (List ℤ)) : List (List ℤ) := (List.range n).map fun c => M.map fun row => row.getD c 0
def rowSc (g : List ℤ) (M : List (List ℤ)) : List (List ℤ) := List.zipWith (fun x row => row.map (x * ·)) g M
def colSc (M : List (List ℤ)) (g : List ℤ) : List (List ℤ) := M.map fun row => List.zipWith (· * ·) row g
def subSh (A B : List (List ℤ)) (ea eb : ℕ) : List (List ℤ) :=
  List.zipWith (List.zipWith fun x y => x * 2 ^ ea - y * 2 ^ eb) A B

/-- `vector of a list`. -/
noncomputable def toV (n : ℕ) (g : List ℤ) (s : ℕ) : Fin n → ℝ := fun i => ((g.getD i.val 0 : ℤ) : ℝ) / 2 ^ s

theorem gD_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : α) (e : β) (hi : i < l.length) :
    (l.map f).getD i e = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem gD_zip {α β γ : Type*} (f : α → β → γ) (l1 : List α) (l2 : List β) (i : ℕ) (d1 : α) (d2 : β) (e : γ)
    (h1 : i < l1.length) (h2 : i < l2.length) : (List.zipWith f l1 l2).getD i e = f (l1.getD i d1) (l2.getD i d2) := by
  simp [List.getD_eq_getElem?_getD, h1, h2]
theorem gD_range {β : Type*} (f : ℕ → β) (n i : ℕ) (e : β) (hi : i < n) : ((List.range n).map f).getD i e = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem shp_lt {m n : ℕ} {L : List (List ℤ)} (h : shp m n L) (i : Fin m) : i.val < L.length := by rw [h.1]; exact i.isLt
theorem shp_lt' {m n : ℕ} {L : List (List ℤ)} (h : shp m n L) (i : Fin m) (j : Fin n) : j.val < (L.getD i.val []).length := by
  rw [h.2 i]; exact j.isLt

theorem mmT_shp {m n k : ℕ} {A BT : List (List ℤ)} (hA : shp m k A) (hB : shp n k BT) : shp m n (mmT A BT) := by
  refine ⟨by simp [mmT, hA.1], fun i => ?_⟩
  rw [mmT, gD_map _ _ _ [] _ (shp_lt hA i)]; simp [hB.1]

theorem mmT_get {m n k : ℕ} {A BT : List (List ℤ)} (hA : shp m k A) (hB : shp n k BT) (i : Fin m) (j : Fin n) :
    ((mmT A BT).getD i.val []).getD j.val 0 = ∑ r : Fin k, (A.getD i.val []).getD r.val 0 * (BT.getD j.val []).getD r.val 0 := by
  rw [mmT, gD_map _ _ _ [] _ (shp_lt hA i), gD_map _ _ _ [] _ (shp_lt hB j), dotL_fin _ _ (hA.2 i) (hB.2 j)]
  exact sum_congr rfl fun r _ => by rw [getD_eq _ 0 r.val (shp_lt' hA i r), getD_eq _ 0 r.val (shp_lt' hB j r)]

theorem toM_mmT {m n k : ℕ} {A BT : List (List ℤ)} (hA : shp m k A) (hB : shp n k BT) (sa sb : ℕ) :
    toM m n (mmT A BT) (sa + sb) = toM m k A sa * (toM n k BT sb)ᵀ := by
  ext i j
  simp only [toM, Matrix.mul_apply, Matrix.transpose_apply, mmT_get hA hB]
  push_cast; rw [sum_div]; refine sum_congr rfl fun r _ => ?_
  rw [pow_add]; field_simp

theorem trL_shp {m n : ℕ} {M : List (List ℤ)} (h : shp m n M) : shp n m (trL n M) := by
  refine ⟨by simp [trL], fun i => ?_⟩
  rw [trL, gD_range _ _ _ _ i.isLt]; simp [h.1]

theorem trL_get {m n : ℕ} {M : List (List ℤ)} (h : shp m n M) (i : Fin n) (j : Fin m) :
    ((trL n M).getD i.val []).getD j.val 0 = (M.getD j.val []).getD i.val 0 := by
  rw [trL, gD_range _ _ _ _ i.isLt, gD_map _ _ _ [] _ (shp_lt h j)]

theorem toM_trL {m n : ℕ} {M : List (List ℤ)} (h : shp m n M) (s : ℕ) : toM n m (trL n M) s = (toM m n M s)ᵀ := by
  ext i j; simp only [toM, Matrix.transpose_apply, trL_get h]

theorem rowSc_shp {m n : ℕ} {g : List ℤ} {M : List (List ℤ)} (hg : g.length = m) (h : shp m n M) : shp m n (rowSc g M) := by
  refine ⟨by simp [rowSc, hg, h.1], fun i => ?_⟩
  rw [rowSc, gD_zip _ _ _ _ 0 [] _ (by rw [hg]; exact i.isLt) (shp_lt h i), List.length_map]; exact h.2 i

theorem toM_rowSc {m n : ℕ} {g : List ℤ} {M : List (List ℤ)} (hg : g.length = m) (h : shp m n M) (sg s : ℕ) :
    toM m n (rowSc g M) (sg + s) = Matrix.diagonal (toV m g sg) * toM m n M s := by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [toM, toV]
  rw [rowSc, gD_zip _ _ _ _ 0 [] _ (by rw [hg]; exact i.isLt) (shp_lt h i), gD_map _ _ _ 0 _ (shp_lt' h i j)]
  push_cast; rw [pow_add]; field_simp

theorem colSc_shp {m n : ℕ} {M : List (List ℤ)} {g : List ℤ} (hg : g.length = n) (h : shp m n M) : shp m n (colSc M g) := by
  refine ⟨by simp [colSc, h.1], fun i => ?_⟩
  rw [colSc, gD_map _ _ _ [] _ (shp_lt h i), List.length_zipWith, h.2 i, hg, min_self]

theorem toM_colSc {m n : ℕ} {M : List (List ℤ)} {g : List ℤ} (hg : g.length = n) (h : shp m n M) (s sg : ℕ) :
    toM m n (colSc M g) (s + sg) = toM m n M s * Matrix.diagonal (toV n g sg) := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [toM, toV]
  rw [colSc, gD_map _ _ _ [] _ (shp_lt h i), gD_zip _ _ _ _ 0 0 _ (shp_lt' h i j) (by rw [hg]; exact j.isLt)]
  push_cast; rw [pow_add]; field_simp

theorem subSh_shp {m n : ℕ} {A B : List (List ℤ)} (hA : shp m n A) (hB : shp m n B) (ea eb : ℕ) : shp m n (subSh A B ea eb) := by
  refine ⟨by simp [subSh, hA.1, hB.1], fun i => ?_⟩
  rw [subSh, gD_zip _ _ _ _ [] [] _ (shp_lt hA i) (shp_lt hB i), List.length_zipWith, hA.2 i, hB.2 i, min_self]

theorem toM_subSh {m n : ℕ} {A B : List (List ℤ)} (hA : shp m n A) (hB : shp m n B) (s sa sb ea eb : ℕ)
    (h1 : s = sa + ea) (h2 : s = sb + eb) : toM m n (subSh A B ea eb) s = toM m n A sa - toM m n B sb := by
  ext i j
  simp only [toM, Matrix.sub_apply]
  rw [subSh, gD_zip _ _ _ _ [] [] _ (shp_lt hA i) (shp_lt hB i), gD_zip _ _ _ _ 0 0 _ (shp_lt' hA i j) (shp_lt' hB i j)]
  push_cast
  have e1 : (2 : ℝ) ^ s = 2 ^ sa * 2 ^ ea := by rw [h1, pow_add]
  have e2 : (2 : ℝ) ^ s = 2 ^ sb * 2 ^ eb := by rw [h2, pow_add]
  rw [sub_div, e1]; nth_rewrite 2 [← e1]; rw [e2]; field_simp

end FiveAxioms.FC.Tab
