import FiveAxioms.FC.TabChk

/-! # FC6: real meaning of a certified H-table row

`e0R eI pI sx x j` is the (token, position) embedding sum given by the data lists, `colR cols SA k` a frame column, `tabR` a stored
table entry. `hrow_sound` turns a passing `chkRow` into
`|H(x, j)_k − cent(e0(x, j)) · F[:, k]| ≤ RADN / (64·2^sx·2^SA·2^SB)`. -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.X

noncomputable def e0R (eI pI : List (List ℤ)) (sx x j : ℕ) : Fin 64 → ℝ :=
  fun e => (((eI.getD x []).getD e.val 0 + (pI.getD j []).getD e.val 0 : ℤ) : ℝ) / 2 ^ sx
noncomputable def colR (cols : List (List ℤ)) (SA k : ℕ) : Fin 64 → ℝ := fun e => ((cols.getD k []).getD e.val 0 : ℝ) / 2 ^ SA
noncomputable def tabR (WB : ℕ) (OFF : ℤ) (np : ℕ) (P : List ℕ) (SB n k : ℕ) : ℝ :=
  ((unpk WB OFF np (P.getD n 0)).getD k 0 : ℝ) / 2 ^ SB

theorem getD_eq {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem hrow_sound (eI pI cols : List (List ℤ)) (sx SA SB : ℕ) (RADN : ℤ) (WB : ℕ) (OFF : ℤ) (np : ℕ) (P : List ℕ)
    (x j n k : ℕ) (hn : n < P.length)
    (h : chkRow (64 * 2 ^ sx * 2 ^ SA) (2 ^ SB) RADN cols (List.zipWith (· + ·) (eI.getD x []) (pI.getD j []))
      (unpk WB OFF np P[n]) = true)
    (he : (eI.getD x []).length = 64) (hp : (pI.getD j []).length = 64) (hk : k < cols.length) (hk2 : k < np)
    (hck : (cols.getD k []).length = 64) :
    |tabR WB OFF np P SB n k - ∑ e : Fin 64, cent (e0R eI pI sx x j) e * colR cols SA k e| ≤
      (RADN : ℝ) / ((64 * 2 ^ sx * 2 ^ SA) * 2 ^ SB) := by
  set v := List.zipWith (· + ·) (eI.getD x []) (pI.getD j [])
  have hv : v.length = 64 := by simp only [v, List.length_zipWith, he, hp]; rfl
  have hck' : cols[k].length = 64 := by rw [← getD_eq cols [] k hk]; exact hck
  have hpk : k < (unpk WB OFF np P[n]).length := by rw [unpk_length]; exact hk2
  have r := chkRow_real sx SA SB RADN cols v _ h hv k hk hpk hck'
  have ht : tabR WB OFF np P SB n k = ((unpk WB OFF np P[n])[k] : ℝ) / 2 ^ SB := by
    simp only [tabR, getD_eq P 0 n hn, getD_eq _ 0 k hpk]
  have hve : ∀ e : Fin 64, e0R eI pI sx x j e = (v[e.val]'(by omega) : ℝ) / 2 ^ sx := by
    intro e
    have h1 : e.val < (eI.getD x []).length := by rw [he]; exact e.isLt
    have h2 : e.val < (pI.getD j []).length := by rw [hp]; exact e.isLt
    simp only [e0R, v, List.getElem_zipWith, getD_eq _ 0 e.val h1, getD_eq _ 0 e.val h2]
  have hc : ∀ e : Fin 64, colR cols SA k e = (cols[k][e.val]'(by omega) : ℝ) / 2 ^ SA := by
    intro e
    have h1 : e.val < cols[k].length := by rw [hck']; exact e.isLt
    simp only [colR, getD_eq cols [] k hk, getD_eq _ 0 e.val h1]
  have hcent : ∀ e : Fin 64, cent (e0R eI pI sx x j) e =
      (v[e.val]'(by omega) : ℝ) / 2 ^ sx - (∑ f : Fin 64, (v[f.val]'(by omega) : ℝ) / 2 ^ sx) / 64 := by
    intro e; simp only [cent, mean, hve]; norm_num
  rw [ht]; simp_rw [hcent, hc]; exact r

end FiveAxioms.FC.Tab
