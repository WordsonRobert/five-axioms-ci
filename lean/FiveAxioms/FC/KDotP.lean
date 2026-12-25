import FiveAxioms.FC.KPack

/-! # FC7: dot products of pre-packed literal vectors

A literal interval vector is stored packed (`Q4`, base `2^200`, see `FC/KLit.lean`) together with its straddle mask
(bit `k` set iff entry `k` straddles 0). `vOK` checks a vector once (digit bounds, canonical parts, `lo ≤ hi`, mask);
`vOKr` does the same for a vector stored reversed (digit `k` holds entry `n-1-k`). For two checked vectors whose masks
have empty intersection, `dotP_eq` computes `dotI` with eight GMP multiplications (`dotP`): no per-entry work at use. -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC.Ev

/-- entry straddles 0. -/
def strB (I : Iv) : Bool := decide (I.lo < 0 ∧ 0 < I.hi)

/-- `lo ≤ hi` and mask bit for the first `m` digits; `r` maps a mask index to its digit. -/
def mOK (X : Q4) (M : ℕ) (r : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => mOK X M r k && decide ((iq X (r k)).lo ≤ (iq X (r k)).hi) && (M.testBit k == strB (iq X (r k)))

theorem mOK_sound (X : Q4) (M : ℕ) (r : ℕ → ℕ) :
    ∀ m, mOK X M r m = true → ∀ k < m, (iq X (r k)).lo ≤ (iq X (r k)).hi ∧ M.testBit k = strB (iq X (r k))
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, h, k, hk => by
    simp only [mOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hrec, hle⟩, hm⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact mOK_sound X M r m hrec k hk
    · exact ⟨hle, hm⟩

/-- checks of a packed vector of length `n` with straddle mask `M`. -/
def vOK (n : ℕ) (X : Q4) (M : ℕ) : Bool :=
  pbB KB n KC X.1 && pbB KB n KC X.2.1 && pbB KB n KC X.2.2.1 && pbB KB n KC X.2.2.2 &&
    canB KB X.1 X.2.1 n && canB KB X.2.2.1 X.2.2.2 n && mOK X M id n

/-- the same for a vector stored reversed (mask bit `j` refers to entry `j`, i.e. digit `n-1-j`). -/
def vOKr (n : ℕ) (X : Q4) (M : ℕ) : Bool :=
  pbB KB n KC X.1 && pbB KB n KC X.2.1 && pbB KB n KC X.2.2.1 && pbB KB n KC X.2.2.2 &&
    canB KB X.1 X.2.1 n && canB KB X.2.2.1 X.2.2.2 n && mOK X M (fun j => n - 1 - j) n

/-- entry `k` of a vector of length `n` stored reversed. -/
def ir (n : ℕ) (X : Q4) (k : ℕ) : Iv := ivR KB n X.1 X.2.1 X.2.2.1 X.2.2.2 k

/-- **packed dot product**. -/
def dotP (P n : ℕ) (X Y : Q4) : Iv :=
  ⟨fdivP P ((kd KB n X.1 Y.1 : ℤ) - kd KB n X.2.2.1 Y.2.1 - kd KB n X.2.1 Y.2.2.1 + kd KB n X.2.2.2 Y.2.2.2),
   cdivP P ((kd KB n X.2.2.1 Y.2.2.1 : ℤ) - kd KB n X.1 Y.2.2.2 - kd KB n X.2.2.2 Y.1 + kd KB n X.2.1 Y.2.1)⟩

theorem vOK_parts {n : ℕ} {X : Q4} {M : ℕ} (r : ℕ → ℕ)
    (h : (pbB KB n KC X.1 && pbB KB n KC X.2.1 && pbB KB n KC X.2.2.1 && pbB KB n KC X.2.2.2 &&
      canB KB X.1 X.2.1 n && canB KB X.2.2.1 X.2.2.2 n && mOK X M r n) = true) :
    (PB KB n KC X.1 ∧ PB KB n KC X.2.1 ∧ PB KB n KC X.2.2.1 ∧ PB KB n KC X.2.2.2) ∧
    (∀ k < n, dg KB X.1 k = 0 ∨ dg KB X.2.1 k = 0) ∧ (∀ k < n, dg KB X.2.2.1 k = 0 ∨ dg KB X.2.2.2 k = 0) ∧
    ∀ k < n, (iq X (r k)).lo ≤ (iq X (r k)).hi ∧ M.testBit k = strB (iq X (r k)) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c1⟩, c2⟩, hm⟩ := h
  exact ⟨⟨pbB_sound h1, pbB_sound h2, pbB_sound h3, pbB_sound h4⟩, canB_sound _ _ _ n c1, canB_sound _ _ _ n c2,
    mOK_sound X M r n hm⟩

theorem dotP_eq (P : ℕ) {n : ℕ} (hn : n ≤ 64) (X Y : Q4) (Mx My : ℕ) (hx : vOK n X Mx = true) (hy : vOKr n Y My = true)
    (hm : Mx &&& My = 0) :
    dotI P (fun k : Fin n => iq X k.val) (fun k : Fin n => ir n Y k.val) = dotP P n X Y := by
  obtain ⟨⟨p1, p2, p3, p4⟩, cx1, cx2, mx⟩ := vOK_parts id hx
  obtain ⟨⟨q1, q2, q3, q4⟩, cy1, cy2, my⟩ := vOK_parts (fun j => n - 1 - j) hy
  have hxOK : ∀ k < n, ivOK KB X.1 X.2.1 X.2.2.1 X.2.2.2 k := fun k hk => ⟨cx1 k hk, cx2 k hk, (mx k hk).1⟩
  have hyOK : ∀ k < n, ivOK KB Y.1 Y.2.1 Y.2.2.1 Y.2.2.2 k := by
    intro k hk
    refine ⟨cy1 k hk, cy2 k hk, ?_⟩
    have := (my (n - 1 - k) (by omega)).1
    rwa [show n - 1 - (n - 1 - k) = k by omega] at this
  have key := dotI_kron P KB n KC KC X.1 X.2.1 X.2.2.1 X.2.2.2 Y.1 Y.2.1 Y.2.2.1 Y.2.2.2 Nat.one_le_two_pow (kc_ok n hn)
    p1 p2 p3 p4 q1 q2 q3 q4 hxOK hyOK (by
      intro k hk ⟨sx, sy⟩
      have bx := (mx k hk).2
      have bY := (my k hk).2
      have h0 : (Mx &&& My).testBit k = false := by rw [hm]; exact Nat.zero_testBit k
      rw [Nat.testBit_and, bx, bY] at h0
      simp only [strB, iq, ivR, ivStr, id] at h0 sx sy
      simp only [Bool.and_eq_false_iff] at h0
      rcases h0 with h0 | h0
      · exact absurd sx (of_decide_eq_false h0)
      · exact absurd sy (of_decide_eq_false h0))
  exact key

/-- the case of a left operand with no straddling entry (mask `0`). -/
theorem dotP_eq0 (P : ℕ) {n : ℕ} (hn : n ≤ 64) (X Y : Q4) (My : ℕ) (hx : vOK n X 0 = true) (hy : vOKr n Y My = true) :
    dotI P (fun k : Fin n => iq X k.val) (fun k : Fin n => ir n Y k.val) = dotP P n X Y :=
  dotP_eq P hn X Y 0 My hx hy (Nat.zero_and My)

end FiveAxioms.FC.Kr
