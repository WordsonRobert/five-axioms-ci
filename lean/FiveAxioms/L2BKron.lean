import FiveAxioms.L2BCheck

/-! Kronecker dot product: correctness of `kdot`. -/

open Finset

namespace FiveAxioms.X.L2B

theorem packF_eq (l : List ℤ) :
    packF l = ∑ e ∈ range l.length, (l.getD e 0 + OFF).toNat * 2 ^ (SL * e) := by
  induction l with
  | nil => simp [packF]
  | cons c cs ih =>
    rw [packF, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    generalize SL = s
    generalize OFF = o
    rw [Nat.mul_zero, pow_zero, Nat.mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Nat.mul_succ, pow_add]; ring

theorem packR_eq (l : List ℤ) :
    packR l = ∑ e ∈ range l.length, (l.getD e 0 + OFF).toNat * 2 ^ (SL * (l.length - 1 - e)) := by
  rw [packR, packF_eq, List.length_reverse, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := Finset.mem_range.1 he
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
  congr 3; omega

/-- Digit extraction: `(L + B^m S + B^(m+1) H) / B^m % B = S` when `L < B^m`, `S < B`. -/
theorem digit_extract (B m L S H : ℕ) (hB : 0 < B) (hL : L < B ^ m) (hS : S < B) :
    (L + B ^ m * S + B ^ (m + 1) * H) / B ^ m % B = S := by
  have hBm : 0 < B ^ m := pow_pos hB m
  have : L + B ^ m * S + B ^ (m + 1) * H = L + B ^ m * (S + B * H) := by rw [pow_succ]; ring
  rw [this, Nat.add_mul_div_left _ _ hBm, Nat.div_eq_of_lt hL, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS]

/-- Kronecker product split for natural-number coefficient vectors bounded by `M`, `n² M² < B`. -/
theorem kron_nat (n B M : ℕ) (a b : ℕ → ℕ) (hn : 0 < n) (hB : 0 < B) (ha : ∀ e < n, a e < M) (hb : ∀ e < n, b e < M)
    (hM : n * n * (M * M) < B) :
    (∑ e ∈ range n, a e * B ^ e) * (∑ e ∈ range n, b e * B ^ (n - 1 - e)) / B ^ (n - 1) % B = ∑ e ∈ range n, a e * b e := by
  set lowS := (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 < p.2)
  set diagS := (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 = p.2)
  set highS := (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.2 < p.1)
  have hprod : (∑ e ∈ range n, a e * B ^ e) * (∑ e ∈ range n, b e * B ^ (n - 1 - e)) =
      ∑ p ∈ range n ×ˢ range n, a p.1 * b p.2 * B ^ (p.1 + (n - 1 - p.2)) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [pow_add]; ring
  have hsplit : ∀ f : ℕ × ℕ → ℕ, ∑ p ∈ range n ×ˢ range n, f p = ∑ p ∈ lowS, f p + ∑ p ∈ diagS, f p + ∑ p ∈ highS, f p := by
    intro f
    have e1 := Finset.sum_filter_add_sum_filter_not (range n ×ˢ range n) (fun p : ℕ × ℕ => p.1 < p.2) f
    have e2 := Finset.sum_filter_add_sum_filter_not ((range n ×ˢ range n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2))
      (fun p : ℕ × ℕ => p.1 = p.2) f
    rw [Finset.filter_filter, Finset.filter_filter] at e2
    have h1 : (range n ×ˢ range n).filter (fun p : ℕ × ℕ => ¬p.1 < p.2 ∧ p.1 = p.2) = diagS :=
      Finset.filter_congr fun p _ => by omega
    have h2 : (range n ×ˢ range n).filter (fun p : ℕ × ℕ => ¬p.1 < p.2 ∧ ¬p.1 = p.2) = highS :=
      Finset.filter_congr fun p _ => by omega
    rw [h1, h2] at e2
    rw [← e1, ← e2, add_assoc]
  -- low part
  set L := ∑ p ∈ lowS, a p.1 * b p.2 * B ^ (p.1 + (n - 1 - p.2))
  have hL : L < B ^ (n - 1) := by
    have hle : L ≤ ∑ p ∈ lowS, M * M * B ^ (n - 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [lowS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have h1 : a p.1 * b p.2 ≤ M * M := Nat.mul_le_mul (ha _ hp.1.1).le (hb _ hp.1.2).le
      have h2 : B ^ (p.1 + (n - 1 - p.2)) ≤ B ^ (n - 2) := Nat.pow_le_pow_right hB (by omega)
      exact Nat.mul_le_mul h1 h2
    have hcard : lowS.card ≤ n * n := by
      calc lowS.card ≤ (range n ×ˢ range n).card := Finset.card_filter_le _ _
        _ = n * n := by simp
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hn1 : n - 1 = (n - 2) + 1 ∨ n = 1 := by omega
    rcases hn1 with h | h
    · rw [h, pow_succ]
      calc L ≤ lowS.card * (M * M * B ^ (n - 2)) := hle
        _ ≤ n * n * (M * M * B ^ (n - 2)) := Nat.mul_le_mul_right _ hcard
        _ = n * n * (M * M) * B ^ (n - 2) := by ring
        _ < B * B ^ (n - 2) := Nat.mul_lt_mul_of_pos_right hM (pow_pos hB _)
        _ = B ^ (n - 2) * B := by ring
    · subst h
      have : lowS = ∅ := by
        ext p; simp only [lowS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
      simp [L, this]
  -- diagonal
  have hD : ∑ p ∈ diagS, a p.1 * b p.2 * B ^ (p.1 + (n - 1 - p.2)) = B ^ (n - 1) * ∑ e ∈ range n, a e * b e := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun p => p.1) (fun e => (e, e)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [diagS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; exact hp.1.1
    · intro e he; simp only [diagS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_coe] at he ⊢; simp [he]
    · intro p hp; simp only [diagS, Finset.mem_filter, Finset.mem_coe] at hp; exact Prod.ext rfl hp.2
    · intro e _; rfl
    · intro p hp
      simp only [diagS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [← hp.2, show p.1 + (n - 1 - p.1) = n - 1 by omega]; ring
  -- high part
  have hH : ∑ p ∈ highS, a p.1 * b p.2 * B ^ (p.1 + (n - 1 - p.2)) =
      B ^ (n - 1 + 1) * ∑ p ∈ highS, a p.1 * b p.2 * B ^ (p.1 - p.2 - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [highS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [show p.1 + (n - 1 - p.2) = (n - 1 + 1) + (p.1 - p.2 - 1) by omega, pow_add]; ring
  have hS : ∑ e ∈ range n, a e * b e < B := by
    calc ∑ e ∈ range n, a e * b e ≤ ∑ _e ∈ range n, M * M :=
          Finset.sum_le_sum fun e he => Nat.mul_le_mul (ha e (Finset.mem_range.1 he)).le (hb e (Finset.mem_range.1 he)).le
      _ = n * (M * M) := by simp
      _ ≤ n * n * (M * M) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n hn)
      _ < B := hM
  rw [hprod, hsplit, hD, hH]
  exact digit_extract B (n - 1) L _ _ hB hL hS

theorem lsum_eq (l : List ℤ) : lsum l = ∑ e ∈ range l.length, l.getD e 0 := by
  have h : ∀ (acc : ℤ) (l : List ℤ), l.foldl (· + ·) acc = acc + ∑ e ∈ range l.length, l.getD e 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]; ring
  rw [lsum, h, zero_add]

/-- `kdot` computes the exact dot product of two length-64 lists with entries in `(−OFF, OFF)`. -/
theorem kdot_eq (x y : List ℤ) (hx : x.length = 64) (hy : y.length = 64) (hxb : ∀ v ∈ x, -OFF < v ∧ v < OFF)
    (hyb : ∀ v ∈ y, -OFF < v ∧ v < OFF) :
    kdot (packF x) (packR y) (lsum x) (lsum y) = ∑ e ∈ range 64, x.getD e 0 * y.getD e 0 := by
  have mem_b : ∀ (l : List ℤ), l.length = 64 → (∀ v ∈ l, -OFF < v ∧ v < OFF) → ∀ e < 64,
      -OFF < l.getD e 0 ∧ l.getD e 0 < OFF := by
    intro l hl hb e he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hb _ (List.getElem_mem _)
  have hOFF : OFF = 2 ^ 30 := rfl
  have nat_b : ∀ (l : List ℤ), l.length = 64 → (∀ v ∈ l, -OFF < v ∧ v < OFF) → ∀ e < 64,
      (l.getD e 0 + OFF).toNat < 2 ^ 31 ∧ (((l.getD e 0 + OFF).toNat : ℕ) : ℤ) = l.getD e 0 + OFF := by
    intro l hl hb e he
    have h := mem_b l hl hb e he
    rw [hOFF] at h ⊢
    constructor <;> omega
  have hk := kron_nat 64 (2 ^ SL) (2 ^ 31) (fun e => (x.getD e 0 + OFF).toNat) (fun e => (y.getD e 0 + OFF).toNat)
    (by norm_num) (by positivity) (fun e he => (nat_b x hx hxb e he).1) (fun e he => (nat_b y hy hyb e he).1)
    (by rw [show SL = 76 from rfl]; norm_num)
  have hpow : ∀ e, (2 : ℕ) ^ (SL * e) = (2 ^ SL) ^ e := fun e => by rw [pow_mul]
  rw [kdot, packF_eq, packR_eq, hx, hy]
  simp only [hpow, show (64 : ℕ) - 1 = 63 from rfl] at hk ⊢
  rw [hk, lsum_eq, lsum_eq, hx, hy]
  push_cast
  rw [Finset.sum_congr rfl fun e he => by rw [(nat_b x hx hxb e (Finset.mem_range.1 he)).2, (nat_b y hy hyb e (Finset.mem_range.1 he)).2]]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range]
  ring

end FiveAxioms.X.L2B
