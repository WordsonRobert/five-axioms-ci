import FiveAxioms.FC.GChk
import FiveAxioms.FC.HSem
import FiveAxioms.FC.OpNorm

/-! # FC6: Gram certificate rows give `‖X v‖ ≤ c ‖v‖` (`opnorm_of_cert`). -/

open Finset

namespace FiveAxioms.FC.Tab

open FiveAxioms.FC

theorem lsum_map_abs (l : List ℤ) {n : ℕ} (hl : l.length = n) : lsum (l.map fun x => |x|) = ∑ j : Fin n, |l[j.val]'(by omega)| := by
  rw [lsum_fin _ (n := n) (by simp [hl])]; simp

theorem gramRow_length (XT L : List (List ℤ)) (cI : ℤ) (e1 e2 e3 n i : ℕ) : (gramRow XT L cI e1 e2 e3 n i).length = n := by
  simp [gramRow]

theorem gramRow_get (XT L : List (List ℤ)) (cI : ℤ) (e1 e2 e3 n i j : ℕ) (hj : j < n) :
    (gramRow XT L cI e1 e2 e3 n i).getD j 0 = (if i = j then cI * cI * 2 ^ e1 else 0) -
      dotL (XT.getD i []) (XT.getD j []) * 2 ^ e2 - dotL (L.getD i []) (L.getD j []) * 2 ^ e3 := by
  rw [getD_eq _ 0 j (by rw [gramRow_length]; exact hj)]; simp [gramRow]

theorem dotL_comm (a b : List ℤ) : dotL a b = dotL b a := by
  unfold dotL; rw [List.zipWith_comm]; simp only [mul_comm]

/-- **Gram certificate.** -/
theorem gram_sound {m n : ℕ} (XT L : List (List ℤ)) (cI : ℤ) (sx sc SL S2 e1 e2 e3 : ℕ)
    (hXT : ∀ i : Fin n, (XT.getD i.val []).length = m) (hL : ∀ i : Fin n, (L.getD i.val []).length = n)
    (h1 : S2 = e1 + 2 * sc) (h2 : S2 = e2 + 2 * sx) (h3 : S2 = e3 + 2 * SL) (hc : 0 ≤ cI)
    (h : ∀ i : Fin n, chkGramRow XT L cI e1 e2 e3 n i.val = true) (v : Fin n → ℝ) :
    X.nrm (fun k : Fin m => ∑ j : Fin n, (((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx * v j) ≤
      ((cI : ℝ) / 2 ^ sc) * X.nrm v := by
  set A : Fin m → Fin n → ℝ := fun k j => (((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx
  set Lr : Fin n → Fin n → ℝ := fun i k => (((L.getD i.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ SL
  set Mr : Fin n → Fin n → ℝ := fun i j => ((gramRow XT L cI e1 e2 e3 n i.val).getD j.val 0 : ℝ) / 2 ^ S2
  have hP : ∀ k : ℕ, (2 : ℝ) ^ k ≠ 0 := fun k => by positivity
  have hdotX : ∀ i j : Fin n, (dotL (XT.getD i.val []) (XT.getD j.val []) : ℝ) = ∑ k : Fin m, (((XT.getD i.val []).getD k.val 0 : ℤ) : ℝ) *
      (((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ) := fun i j => by
    rw [dotL_fin _ _ (hXT i) (hXT j)]; push_cast
    exact sum_congr rfl fun k _ => by rw [getD_eq _ 0 k.val (by rw [hXT i]; exact k.isLt), getD_eq _ 0 k.val (by rw [hXT j]; exact k.isLt)]
  have hdotL : ∀ i j : Fin n, (dotL (L.getD i.val []) (L.getD j.val []) : ℝ) = ∑ k : Fin n, (((L.getD i.val []).getD k.val 0 : ℤ) : ℝ) *
      (((L.getD j.val []).getD k.val 0 : ℤ) : ℝ) := fun i j => by
    rw [dotL_fin _ _ (hL i) (hL j)]; push_cast
    exact sum_congr rfl fun k _ => by rw [getD_eq _ 0 k.val (by rw [hL i]; exact k.isLt), getD_eq _ 0 k.val (by rw [hL j]; exact k.isLt)]
  refine opnorm_of_cert A Lr Mr _ (by positivity) ?_ ?_ ?_ v
  · intro i j
    simp only [Mr, A, Lr, gramRow_get _ _ _ _ _ _ _ _ _ j.isLt]
    push_cast
    rw [hdotX, hdotL]
    have e1' : (2 : ℝ) ^ S2 = 2 ^ e1 * 2 ^ (2 * sc) := by rw [h1, pow_add]
    have e2' : (2 : ℝ) ^ S2 = 2 ^ e2 * 2 ^ (2 * sx) := by rw [h2, pow_add]
    have e3' : (2 : ℝ) ^ S2 = 2 ^ e3 * 2 ^ (2 * SL) := by rw [h3, pow_add]
    have t2 : (∑ k : Fin m, (((XT.getD i.val []).getD k.val 0 : ℤ) : ℝ) * (((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ)) * 2 ^ e2 / 2 ^ S2 =
        ∑ k : Fin m, (((XT.getD i.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx * ((((XT.getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ sx) := by
      rw [e2', sum_mul, sum_div]; refine sum_congr rfl fun k _ => ?_; rw [two_mul, pow_add]; field_simp
    have t3 : (∑ k : Fin n, (((L.getD i.val []).getD k.val 0 : ℤ) : ℝ) * (((L.getD j.val []).getD k.val 0 : ℤ) : ℝ)) * 2 ^ e3 / 2 ^ S2 =
        ∑ k : Fin n, (((L.getD i.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ SL * ((((L.getD j.val []).getD k.val 0 : ℤ) : ℝ) / 2 ^ SL) := by
      rw [e3', sum_mul, sum_div]; refine sum_congr rfl fun k _ => ?_; rw [two_mul, pow_add]; field_simp
    have t1 : ((if i.val = j.val then (cI : ℝ) * cI * 2 ^ e1 else 0) / 2 ^ S2) = if i = j then ((cI : ℝ) / 2 ^ sc) ^ 2 else 0 := by
      by_cases hij : i = j
      · rw [if_pos (congrArg Fin.val hij), if_pos hij, e1', two_mul, pow_add]; field_simp
      · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij, zero_div]
    rw [sub_div, sub_div, t2, t3]
    have t1' : ((if i.val = j.val then ((cI : ℝ) * cI * 2 ^ e1) else 0) / 2 ^ S2) = if i = j then ((cI : ℝ) / 2 ^ sc) ^ 2 else 0 := t1
    push_cast at t1' ⊢
    rw [t1']; ring
  · intro i j
    simp only [Mr, gramRow_get _ _ _ _ _ _ _ _ _ j.isLt, gramRow_get _ _ _ _ _ _ _ _ _ i.isLt, dotL_comm (XT.getD j.val []),
      dotL_comm (L.getD j.val [])]
    by_cases hij : i.val = j.val
    · rw [if_pos hij, if_pos hij.symm]
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  · intro i
    have k := h i
    simp only [chkGramRow, decide_eq_true_eq] at k
    rw [lsum_map_abs _ (gramRow_length _ _ _ _ _ _ _ _)] at k
    have kR : ((∑ j : Fin n, |(gramRow XT L cI e1 e2 e3 n i.val)[j.val]'(by rw [gramRow_length]; exact j.isLt)| : ℤ) : ℝ) ≤
        ((2 * (gramRow XT L cI e1 e2 e3 n i.val).getD i.val 0 : ℤ) : ℝ) := by exact_mod_cast k
    push_cast at kR
    have hS : (0 : ℝ) < 2 ^ S2 := by positivity
    have eM : ∀ j : Fin n, |Mr i j| = |((gramRow XT L cI e1 e2 e3 n i.val)[j.val]'(by rw [gramRow_length]; exact j.isLt) : ℝ)| / 2 ^ S2 := by
      intro j; simp only [Mr]; rw [abs_div, abs_of_pos hS, getD_eq _ 0 j.val (by rw [gramRow_length]; exact j.isLt)]
    have hsum : ∑ j, |Mr i j| ≤ 2 * Mr i i := by
      simp only [eM, ← sum_div, Mr]; rw [div_le_iff₀ hS]; field_simp; linarith
    have hsplit := Finset.add_sum_erase univ (fun j => |Mr i j|) (mem_univ i)
    have hab : Mr i i ≤ |Mr i i| := le_abs_self _
    linarith

end FiveAxioms.FC.Tab
