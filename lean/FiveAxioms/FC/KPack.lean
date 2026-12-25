import FiveAxioms.FC.KAt

/-! # FC7: in-kernel packing

`pk4 x` packs an interval vector into four base-`2^200` Nats (`lo⁺, lo⁻, hi⁺, hi⁻`); `okV x` checks the digit bound.
`vmK` is a Kronecker matrix-vector product on the packed form, and `vmK_eq` proves it equal to `dotQ` for a matrix
given by checked packed columns. A stage certificate can then compute whole chains (LN → affine → matrix → …) inside
one `decide`, with no intermediate literals. -/

namespace FiveAxioms.FC.Kr

open Finset FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC.Ev

/-- little-endian base-`B` packing of a digit list. -/
def packL (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * packL B ds

theorem packL_lt (B : ℕ) : ∀ ds : List ℕ, (∀ d ∈ ds, d < B) → packL B ds < B ^ ds.length
  | [], _ => by simp [packL]
  | d :: ds, h => by
    have hd := h d (by simp)
    have ih := packL_lt B ds fun x hx => h x (by simp [hx])
    simp only [packL, List.length_cons, pow_succ]
    have : B * packL B ds + B ≤ B * B ^ ds.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    nlinarith

theorem dg_packL (B : ℕ) (hB : 1 ≤ B) : ∀ (ds : List ℕ), (∀ d ∈ ds, d < B) → ∀ k, dg B (packL B ds) k = ds.getD k 0
  | [], _, k => by simp [packL, dg]
  | d :: ds, h, 0 => by
    have hd := h d (by simp)
    simp only [packL, dg, pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  | d :: ds, h, k + 1 => by
    have hd := h d (by simp)
    have ih := dg_packL B hB ds (fun x hx => h x (by simp [hx])) k
    rw [← dg_succ]; simp only [packL, List.getD_cons_succ]
    rw [show (d + B * packL B ds) / B = packL B ds by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, zero_add]]
    exact ih

/-- packing of `x : Fin n → ℕ`. -/
def pkN {n : ℕ} (x : Fin n → ℕ) : ℕ := packL KB (List.ofFn x)

theorem dg_pkN {n : ℕ} (x : Fin n → ℕ) (hx : ∀ k, x k < KB) (k : Fin n) : dg KB (pkN x) k.val = x k := by
  rw [pkN, dg_packL KB Nat.one_le_two_pow _ (by simpa using fun k => hx k)]
  simp

theorem pb_pkN {n : ℕ} (x : Fin n → ℕ) (hx : ∀ k, x k ≤ KC) : PB KB n KC (pkN x) := by
  have hlt : ∀ k, x k < KB := fun k => lt_of_le_of_lt (hx k) (by decide)
  refine ⟨?_, fun k hk => ?_⟩
  · have := packL_lt KB (List.ofFn x) (by simpa using hlt); simpa [pkN] using this
  · have := dg_pkN x hlt ⟨k, hk⟩; simp only at this; rw [this]; exact hx _

/-- the packed form of an interval vector. -/
def pk4 {n : ℕ} (x : Fin n → Iv) : Q4 :=
  (pkN fun k => (x k).lo.toNat, pkN fun k => (-(x k).lo).toNat, pkN fun k => (x k).hi.toNat, pkN fun k => (-(x k).hi).toNat)

/-- digit bound for packing. -/
def okV {n : ℕ} (x : Fin n → Iv) : Bool := decide (∀ k, (x k).lo.natAbs ≤ KC ∧ (x k).hi.natAbs ≤ KC)

theorem okV_parts {n : ℕ} {x : Fin n → Iv} (h : okV x = true) (k : Fin n) :
    (x k).lo.toNat ≤ KC ∧ (-(x k).lo).toNat ≤ KC ∧ (x k).hi.toNat ≤ KC ∧ (-(x k).hi).toNat ≤ KC := by
  simp only [okV, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h k
  omega

theorem ivP_pk4 {n : ℕ} {x : Fin n → Iv} (h : okV x = true) (k : Fin n) :
    ivP KB (pk4 x).1 (pk4 x).2.1 (pk4 x).2.2.1 (pk4 x).2.2.2 k.val = x k := by
  have hb := fun k => okV_parts h k
  have lt : ∀ y : ℕ, y ≤ KC → y < KB := fun y hy => lt_of_le_of_lt hy (by decide)
  simp only [pk4, ivP]
  rw [dg_pkN _ (fun k => lt _ (hb k).1), dg_pkN _ (fun k => lt _ (hb k).2.1), dg_pkN _ (fun k => lt _ (hb k).2.2.1),
    dg_pkN _ (fun k => lt _ (hb k).2.2.2)]
  cases hx : x k with
  | mk lo hi => simp only; congr 1 <;> omega

theorem chkW_sound (n : ℕ) (PL QL : ℕ → ℕ) : ∀ m, chkW n PL QL m = true → ∀ f < m,
    PB KB n KC (PL f) ∧ PB KB n KC (QL f) ∧ ∀ j < n, dg KB (PL f) j = 0 ∨ dg KB (QL f) j = 0
  | 0, _, f, hf => absurd hf (Nat.not_lt_zero _)
  | m + 1, h, f, hf => by
    simp only [chkW, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | rfl
    · exact chkW_sound n PL QL m h.1.1.1 f hf
    · exact ⟨pbB_sound h.1.1.2, pbB_sound h.1.2, canB_sound _ _ _ n h.2⟩

/-- Kronecker matrix-vector product on the packed form. -/
def vmK {n m : ℕ} (s : ℕ) (x : Fin n → Iv) (PL QL : ℕ → ℕ) : Fin m → Iv :=
  let p := pk4 x
  fun f => kQ KB n s p.1 p.2.1 p.2.2.1 p.2.2.2 (PL f.val) (QL f.val)

theorem vmK_eq {n m : ℕ} (hn : n ≤ 64) (M : Fin n → Fin m → ℚ) (s : ℕ) (PL QL : ℕ → ℕ)
    (hM : ∀ (a : Fin n) (f : Fin m), M a f = (wP KB n (PL f.val) (QL f.val) a.val : ℚ) / 2 ^ s) (hW : chkW n PL QL m = true)
    (x : Fin n → Iv) (hx : okV x = true) (f : Fin m) : dotQ x (fun a => M a f) = vmK s x PL QL f := by
  have hb := fun k => okV_parts hx k
  have ex : x = fun k : Fin n => ivP KB (pk4 x).1 (pk4 x).2.1 (pk4 x).2.2.1 (pk4 x).2.2.2 k.val :=
    funext fun k => (ivP_pk4 hx k).symm
  have hw := chkW_sound n PL QL m hW f.val f.2
  have eM : (fun a => M a f) = fun k : Fin n => (wP KB n (PL f.val) (QL f.val) k : ℚ) / 2 ^ s := funext fun a => hM a f
  rw [eM]; conv_lhs => rw [ex]
  exact dotQ_kron KB n s KC KC _ _ _ _ _ _ Nat.one_le_two_pow (kc_ok n hn) (pb_pkN _ fun k => (hb k).1)
    (pb_pkN _ fun k => (hb k).2.1) (pb_pkN _ fun k => (hb k).2.2.1) (pb_pkN _ fun k => (hb k).2.2.2) hw.1 hw.2.1 hw.2.2

end FiveAxioms.FC.Kr
