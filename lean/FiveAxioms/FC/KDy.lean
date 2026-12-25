import FiveAxioms.FC.EIv

/-! FC7: dyadic-weight primitives (`dotQ` with weights `m/2^s`) in integer form. -/

namespace FiveAxioms.FC.Ev
open FiveAxioms.X FiveAxioms.FC.Tab Finset

def tlZ (I : Iv) (m : ℤ) : ℤ := if 0 ≤ m then I.lo * m else I.hi * m
def thZ (I : Iv) (m : ℤ) : ℤ := if 0 ≤ m then I.hi * m else I.lo * m
def dotZ {n : ℕ} (x : Fin n → Iv) (m : Fin n → ℤ) (s : ℕ) : Iv :=
  ⟨(∑ k, tlZ (x k) (m k)) / 2 ^ s, -((-(∑ k, thZ (x k) (m k))) / 2 ^ s)⟩

theorem nonneg_dy (m : ℤ) (s : ℕ) : (0 ≤ (m : ℚ) / 2 ^ s) ↔ 0 ≤ m := by
  rw [div_nonneg_iff]; constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact_mod_cast h
    · exact absurd h (not_le.2 (by positivity))
  · intro h; exact Or.inl ⟨by exact_mod_cast h, by positivity⟩

theorem tlo_dy (I : Iv) (m : ℤ) (s : ℕ) : tlo I ((m : ℚ) / 2 ^ s) = ((tlZ I m : ℤ) : ℚ) / 2 ^ s := by
  simp only [tlo, tlZ, nonneg_dy]; split_ifs <;> push_cast <;> ring

theorem thi_dy (I : Iv) (m : ℤ) (s : ℕ) : thi I ((m : ℚ) / 2 ^ s) = ((thZ I m : ℤ) : ℚ) / 2 ^ s := by
  simp only [thi, thZ, nonneg_dy]; split_ifs <;> push_cast <;> ring

theorem floor_dy (N : ℤ) (s : ℕ) : ⌊(N : ℚ) / 2 ^ s⌋ = N / 2 ^ s := by
  have := Int.floor_div_natCast (N : ℚ) (2 ^ s); push_cast at this; rw [this, Int.floor_intCast]

theorem ceil_dy (N : ℤ) (s : ℕ) : ⌈(N : ℚ) / 2 ^ s⌉ = -((-N) / 2 ^ s) := by
  have h : ⌈(N : ℚ) / 2 ^ s⌉ = -⌊-((N : ℚ) / 2 ^ s)⌋ := by rw [Int.floor_neg, neg_neg]
  rw [h, ← floor_dy]; congr 2; push_cast; ring

theorem dotQ_dy {n : ℕ} (x : Fin n → Iv) (m : Fin n → ℤ) (s : ℕ) :
    dotQ x (fun k => (m k : ℚ) / 2 ^ s) = dotZ x m s := by
  simp only [dotQ, dotZ, tlo_dy, thi_dy, ← Finset.sum_div]
  rw [show (∑ k, ((tlZ (x k) (m k) : ℤ) : ℚ)) = ((∑ k, tlZ (x k) (m k) : ℤ) : ℚ) by push_cast; rfl,
      show (∑ k, ((thZ (x k) (m k) : ℤ) : ℚ)) = ((∑ k, thZ (x k) (m k) : ℤ) : ℚ) by push_cast; rfl, floor_dy, ceil_dy]

end FiveAxioms.FC.Ev
