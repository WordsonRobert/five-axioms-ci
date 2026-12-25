import FiveAxioms.FC.Kron
import FiveAxioms.FC.KDy

/-! # FC7: packed interval vectors and Kronecker `dotQ`

An interval vector is stored as four packed Nats `(L⁺, L⁻, H⁺, H⁻)`: entry `k` is `[L⁺_k − L⁻_k, H⁺_k − H⁻_k]`.
A weight column is stored reversed as `(P, Q)`, canonical (`P_j = 0 ∨ Q_j = 0`): weight `k` is `P_(n−1−k) − Q_(n−1−k)`. -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Ev FiveAxioms.FC.Tab

/-- packed interval vector, entry `k`. -/
def ivP (B L1 L2 H1 H2 k : ℕ) : Iv := ⟨(dg B L1 k : ℤ) - dg B L2 k, (dg B H1 k : ℤ) - dg B H2 k⟩

/-- packed reversed weight column, entry `k`. -/
def wP (B n P Q k : ℕ) : ℤ := (dg B P (n - 1 - k) : ℤ) - dg B Q (n - 1 - k)

/-- the Kronecker digit. -/
def kd (B n X Y : ℕ) : ℕ := X * Y / B ^ (n - 1) % B

theorem tlZ_split (l1 l2 h1 h2 p q : ℕ) (hc : p = 0 ∨ q = 0) :
    tlZ ⟨(l1 : ℤ) - l2, (h1 : ℤ) - h2⟩ ((p : ℤ) - q) = (l1 * p : ℤ) - l2 * p - h1 * q + h2 * q := by
  rcases hc with rfl | rfl
  · simp only [tlZ, Nat.cast_zero, zero_sub, Left.nonneg_neg_iff, Nat.cast_nonpos]
    split_ifs with h
    · subst h; ring
    · ring
  · simp only [tlZ, Nat.cast_zero, sub_zero, Nat.cast_nonneg, ite_true]; ring

theorem thZ_split (l1 l2 h1 h2 p q : ℕ) (hc : p = 0 ∨ q = 0) :
    thZ ⟨(l1 : ℤ) - l2, (h1 : ℤ) - h2⟩ ((p : ℤ) - q) = (h1 * p : ℤ) - h2 * p - l1 * q + l2 * q := by
  rcases hc with rfl | rfl
  · simp only [thZ, Nat.cast_zero, zero_sub, Left.nonneg_neg_iff, Nat.cast_nonpos]
    split_ifs with h
    · subst h; ring
    · ring
  · simp only [thZ, Nat.cast_zero, sub_zero, Nat.cast_nonneg, ite_true]; ring

/-- `Σ_k L_k · P_(n−1−k)` as a Kronecker digit, cast to ℤ. -/
theorem kd_eq (B n C C' X Y : ℕ) (hB : 1 ≤ B) (hX : X < B ^ n) (hY : Y < B ^ n) (ha : ∀ k < n, dg B X k ≤ C)
    (hm : ∀ k < n, dg B Y k ≤ C') (hC : n * n * C * C' < B) :
    ((kd B n X Y : ℕ) : ℤ) = ∑ k ∈ range n, ((dg B X k : ℤ) * (dg B Y (n - 1 - k) : ℤ)) := by
  rw [kd, kdot B n C C' X Y hB hX hY ha hm hC]; push_cast; rfl

/-- bounds of a packed literal: `X < B^n` and every digit `≤ C`. -/
structure PB (B n C X : ℕ) : Prop where
  lt : X < B ^ n
  le : ∀ k < n, dg B X k ≤ C

/-- **Kronecker `dotQ`**: for a packed interval vector and a canonical packed weight column with dyadic scale `2^s`. -/
theorem dotQ_kron (B n s C C' L1 L2 H1 H2 P Q : ℕ) (hB : 1 ≤ B) (hC : n * n * C * C' < B)
    (h1 : PB B n C L1) (h2 : PB B n C L2) (h3 : PB B n C H1) (h4 : PB B n C H2) (hP : PB B n C' P) (hQ : PB B n C' Q)
    (hc : ∀ j < n, dg B P j = 0 ∨ dg B Q j = 0) :
    dotQ (fun k : Fin n => ivP B L1 L2 H1 H2 k) (fun k : Fin n => (wP B n P Q k : ℚ) / 2 ^ s) =
      ⟨((kd B n L1 P : ℤ) - kd B n L2 P - kd B n H1 Q + kd B n H2 Q) / 2 ^ s,
       -((-((kd B n H1 P : ℤ) - kd B n H2 P - kd B n L1 Q + kd B n L2 Q)) / 2 ^ s)⟩ := by
  have e := dotQ_dy (fun k : Fin n => ivP B L1 L2 H1 H2 k) (fun k : Fin n => wP B n P Q k) s
  rw [e, dotZ]
  have hcan : ∀ k < n, dg B P (n - 1 - k) = 0 ∨ dg B Q (n - 1 - k) = 0 := fun k hk => hc _ (by omega)
  have slo : ∑ k : Fin n, tlZ (ivP B L1 L2 H1 H2 k) (wP B n P Q k) =
      (kd B n L1 P : ℤ) - kd B n L2 P - kd B n H1 Q + kd B n H2 Q := by
    rw [Fin.sum_univ_eq_sum_range (fun k => tlZ (ivP B L1 L2 H1 H2 k) (wP B n P Q k)),
      kd_eq B n C C' L1 P hB h1.lt hP.lt h1.le hP.le hC, kd_eq B n C C' L2 P hB h2.lt hP.lt h2.le hP.le hC,
      kd_eq B n C C' H1 Q hB h3.lt hQ.lt h3.le hQ.le hC, kd_eq B n C C' H2 Q hB h4.lt hQ.lt h4.le hQ.le hC,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [ivP, wP]; exact tlZ_split _ _ _ _ _ _ (hcan k (mem_range.1 hk))
  have shi : ∑ k : Fin n, thZ (ivP B L1 L2 H1 H2 k) (wP B n P Q k) =
      (kd B n H1 P : ℤ) - kd B n H2 P - kd B n L1 Q + kd B n L2 Q := by
    rw [Fin.sum_univ_eq_sum_range (fun k => thZ (ivP B L1 L2 H1 H2 k) (wP B n P Q k)),
      kd_eq B n C C' H1 P hB h3.lt hP.lt h3.le hP.le hC, kd_eq B n C C' H2 P hB h4.lt hP.lt h4.le hP.le hC,
      kd_eq B n C C' L1 Q hB h1.lt hQ.lt h1.le hQ.le hC, kd_eq B n C C' L2 Q hB h2.lt hQ.lt h2.le hQ.le hC,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [ivP, wP]; exact thZ_split _ _ _ _ _ _ (hcan k (mem_range.1 hk))
  rw [slo, shi]

/-! ### interval × interval dots -/

set_option maxHeartbeats 2000000 in
theorem clo_split (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hs : ¬ (a < 0 ∧ 0 < b ∧ c < 0 ∧ 0 < d)) :
    clo ⟨a, b⟩ ⟨c, d⟩ = max a 0 * max c 0 - max b 0 * max (-c) 0 - max (-a) 0 * max d 0 + max (-b) 0 * max (-d) 0 := by
  simp only [clo, max_def]
  split_ifs <;> (try omega) <;> (simp only [min_def]; split_ifs <;> nlinarith)

theorem chi_neg (a b c d : ℤ) : chi ⟨a, b⟩ ⟨c, d⟩ = -clo ⟨a, b⟩ ⟨-d, -c⟩ := by
  simp only [chi, clo, mul_neg, min_neg_neg, neg_neg]
  rw [max_comm (a * d) (a * c), max_comm (b * d) (b * c)]

theorem chi_split (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hs : ¬ (a < 0 ∧ 0 < b ∧ c < 0 ∧ 0 < d)) :
    chi ⟨a, b⟩ ⟨c, d⟩ = max b 0 * max d 0 - max a 0 * max (-d) 0 - max (-b) 0 * max c 0 + max (-a) 0 * max (-c) 0 := by
  rw [chi_neg, clo_split a b (-d) (-c) hab (by omega) (by omega), neg_neg, neg_neg]; ring

theorem pos_part (p q : ℕ) (h : p = 0 ∨ q = 0) : max ((p : ℤ) - q) 0 = p := by rcases h with rfl | rfl <;> simp
theorem neg_part (p q : ℕ) (h : p = 0 ∨ q = 0) : max (-((p : ℤ) - q)) 0 = q := by rcases h with rfl | rfl <;> simp

/-- packed interval vector stored reversed: entry `k` is digit `n − 1 − k`. -/
def ivR (B n L1 L2 H1 H2 k : ℕ) : Iv := ivP B L1 L2 H1 H2 (n - 1 - k)

/-- validity of entry `k` of a packed interval vector: canonical parts and `lo ≤ hi`. -/
def ivOK (B L1 L2 H1 H2 k : ℕ) : Prop :=
  (dg B L1 k = 0 ∨ dg B L2 k = 0) ∧ (dg B H1 k = 0 ∨ dg B H2 k = 0) ∧ (ivP B L1 L2 H1 H2 k).lo ≤ (ivP B L1 L2 H1 H2 k).hi

/-- entry `k` straddles 0. -/
def ivStr (I : Iv) : Prop := I.lo < 0 ∧ 0 < I.hi

/-- **Kronecker `dotI`**. -/
theorem dotI_kron (P B n C C' X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℕ) (hB : 1 ≤ B) (hC : n * n * C * C' < B)
    (h1 : PB B n C X1) (h2 : PB B n C X2) (h3 : PB B n C X3) (h4 : PB B n C X4)
    (g1 : PB B n C' Y1) (g2 : PB B n C' Y2) (g3 : PB B n C' Y3) (g4 : PB B n C' Y4)
    (hx : ∀ k < n, ivOK B X1 X2 X3 X4 k) (hy : ∀ k < n, ivOK B Y1 Y2 Y3 Y4 k)
    (hs : ∀ k < n, ¬ (ivStr (ivP B X1 X2 X3 X4 k) ∧ ivStr (ivR B n Y1 Y2 Y3 Y4 k))) :
    dotI P (fun k : Fin n => ivP B X1 X2 X3 X4 k) (fun k : Fin n => ivR B n Y1 Y2 Y3 Y4 k) =
      ⟨fdivP P ((kd B n X1 Y1 : ℤ) - kd B n X3 Y2 - kd B n X2 Y3 + kd B n X4 Y4),
       cdivP P ((kd B n X3 Y3 : ℤ) - kd B n X1 Y4 - kd B n X4 Y1 + kd B n X2 Y2)⟩ := by
  have hc : ∀ k < n, clo (ivP B X1 X2 X3 X4 k) (ivR B n Y1 Y2 Y3 Y4 k) =
      (dg B X1 k : ℤ) * dg B Y1 (n - 1 - k) - (dg B X3 k : ℤ) * dg B Y2 (n - 1 - k) -
        (dg B X2 k : ℤ) * dg B Y3 (n - 1 - k) + (dg B X4 k : ℤ) * dg B Y4 (n - 1 - k) ∧
      chi (ivP B X1 X2 X3 X4 k) (ivR B n Y1 Y2 Y3 Y4 k) =
      (dg B X3 k : ℤ) * dg B Y3 (n - 1 - k) - (dg B X1 k : ℤ) * dg B Y4 (n - 1 - k) -
        (dg B X4 k : ℤ) * dg B Y1 (n - 1 - k) + (dg B X2 k : ℤ) * dg B Y2 (n - 1 - k) := by
    intro k hk
    obtain ⟨xa, xb, xle⟩ := hx k hk
    obtain ⟨ya, yb, yle⟩ := hy (n - 1 - k) (by omega)
    have hs' := hs k hk
    simp only [ivR, ivP, ivStr] at hs' xle yle ⊢
    constructor
    · rw [clo_split _ _ _ _ xle yle (by tauto), pos_part _ _ xa, neg_part _ _ xa, pos_part _ _ xb, neg_part _ _ xb,
        pos_part _ _ ya, neg_part _ _ ya, pos_part _ _ yb, neg_part _ _ yb]
    · rw [chi_split _ _ _ _ xle yle (by tauto), pos_part _ _ xa, neg_part _ _ xa, pos_part _ _ xb, neg_part _ _ xb,
        pos_part _ _ ya, neg_part _ _ ya, pos_part _ _ yb, neg_part _ _ yb]
  simp only [dotI]
  congr 1
  · congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => clo (ivP B X1 X2 X3 X4 k) (ivR B n Y1 Y2 Y3 Y4 k)),
      kd_eq B n C C' X1 Y1 hB h1.lt g1.lt h1.le g1.le hC, kd_eq B n C C' X3 Y2 hB h3.lt g2.lt h3.le g2.le hC,
      kd_eq B n C C' X2 Y3 hB h2.lt g3.lt h2.le g3.le hC, kd_eq B n C C' X4 Y4 hB h4.lt g4.lt h4.le g4.le hC,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => (hc k (mem_range.1 hk)).1
  · congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => chi (ivP B X1 X2 X3 X4 k) (ivR B n Y1 Y2 Y3 Y4 k)),
      kd_eq B n C C' X3 Y3 hB h3.lt g3.lt h3.le g3.le hC, kd_eq B n C C' X1 Y4 hB h1.lt g4.lt h1.le g4.le hC,
      kd_eq B n C C' X4 Y1 hB h4.lt g1.lt h4.le g1.le hC, kd_eq B n C C' X2 Y2 hB h2.lt g2.lt h2.le g2.le hC,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => (hc k (mem_range.1 hk)).2

end FiveAxioms.FC.Kr

/-! ### Bool checkers -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Ev FiveAxioms.FC.Tab

/-- every digit `k < n` of `X` is `≤ C`. -/
def allLe (B X C : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => allLe B X C k && decide (dg B X k ≤ C)

theorem allLe_sound (B X C : ℕ) : ∀ n, allLe B X C n = true → ∀ k < n, dg B X k ≤ C
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allLe_sound B X C n h.1 k hk
    · exact h.2

/-- packed-literal bounds as one Bool. -/
def pbB (B n C X : ℕ) : Bool := decide (X < B ^ n) && allLe B X C n

theorem pbB_sound {B n C X : ℕ} (h : pbB B n C X = true) : PB B n C X := by
  simp only [pbB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, allLe_sound B X C n h.2⟩

/-- canonical ± parts. -/
def canB (B P Q : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => canB B P Q k && (dg B P k == 0 || dg B Q k == 0)

theorem canB_sound (B P Q : ℕ) : ∀ n, canB B P Q n = true → ∀ k < n, dg B P k = 0 ∨ dg B Q k = 0
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [canB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact canB_sound B P Q n h.1 k hk
    · exact h.2

/-- the integer result of a Kronecker `dotQ` (before comparing with the stored output). -/
def kQ (B n s L1 L2 H1 H2 P Q : ℕ) : Iv :=
  ⟨((kd B n L1 P : ℤ) - kd B n L2 P - kd B n H1 Q + kd B n H2 Q) / 2 ^ s,
   -((-((kd B n H1 P : ℤ) - kd B n H2 P - kd B n L1 Q + kd B n L2 Q)) / 2 ^ s)⟩

/-- **stage check** `vmI x M f = out f` for `f < m`, with weight columns `(PL f, QL f)`. -/
def chkVm (B n C' s L1 L2 H1 H2 : ℕ) (PL QL : ℕ → ℕ) (O1 O2 O3 O4 : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => chkVm B n C' s L1 L2 H1 H2 PL QL O1 O2 O3 O4 f && pbB B n C' (PL f) && pbB B n C' (QL f) &&
      canB B (PL f) (QL f) n && kQ B n s L1 L2 H1 H2 (PL f) (QL f) == ivP B O1 O2 O3 O4 f

theorem chkVm_sound (B n C C' s L1 L2 H1 H2 : ℕ) (PL QL : ℕ → ℕ) (O1 O2 O3 O4 : ℕ) (hB : 1 ≤ B)
    (hC : n * n * C * C' < B) (h1 : PB B n C L1) (h2 : PB B n C L2) (h3 : PB B n C H1) (h4 : PB B n C H2) :
    ∀ m, chkVm B n C' s L1 L2 H1 H2 PL QL O1 O2 O3 O4 m = true → ∀ f < m,
      dotQ (fun k : Fin n => ivP B L1 L2 H1 H2 k) (fun k : Fin n => (wP B n (PL f) (QL f) k : ℚ) / 2 ^ s) =
        ivP B O1 O2 O3 O4 f
  | 0, _, f, hf => absurd hf (Nat.not_lt_zero _)
  | m + 1, h, f, hf => by
    simp only [chkVm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hrec, hp⟩, hq⟩, hc⟩, he⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | rfl
    · exact chkVm_sound B n C C' s L1 L2 H1 H2 PL QL O1 O2 O3 O4 hB hC h1 h2 h3 h4 m hrec f hf
    · rw [dotQ_kron B n s C C' L1 L2 H1 H2 (PL f) (QL f) hB hC h1 h2 h3 h4 (pbB_sound hp) (pbB_sound hq)
        (canB_sound B _ _ n hc), ← he]; rfl

end FiveAxioms.FC.Kr
