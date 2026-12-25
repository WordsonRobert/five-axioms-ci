import FiveAxioms.Explain
import FiveAxioms.A8.Cols
import FiveAxioms.A8.V0
import FiveAxioms.A8.V1
import FiveAxioms.A8.V2
import FiveAxioms.A8.V3
import FiveAxioms.A8.V4
import FiveAxioms.A8.V5
import FiveAxioms.A8.V6
import FiveAxioms.A8.V7
import FiveAxioms.A8.Q0
import FiveAxioms.A8.Q1
import FiveAxioms.A8.Q2
import FiveAxioms.A8.Q3
import FiveAxioms.A8.Q4
import FiveAxioms.A8.Q5
import FiveAxioms.A8.Q6
import FiveAxioms.A8.Q7
/-! A8: kernel-checked all-contexts layer-1 previous-token theorem for the A0 seed-0 checkpoint. -/
open FiveAxioms
namespace FiveAxioms.A8

theorem vall (t : Fin 8) : ∀ k, D0.chkVec t k = true := by
  fin_cases t
  · exact vec0
  · exact vec1
  · exact vec2
  · exact vec3
  · exact vec4
  · exact vec5
  · exact vec6
  · exact vec7

theorem qall (b : Fin 8) : ∀ i, D0.chkQuery b i = true := by
  fin_cases b
  · exact qb0
  · exact qb1
  · exact qb2
  · exact qb3
  · exact qb4
  · exact qb5
  · exact qb6
  · exact qb7

/-- For every context `c ∈ [8]^63` and every position `1 ≤ i ≤ 62`, the trained model's layer-1 attention from `i` to `i − 1` is at least
`1 − λ(c_(i−1), c_i, i)`, where `λ = D0.lam / 2^30` is the certified table. -/
theorem a0_layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - (D0.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ D0.θ.attn c i j :=
  ProvedX.l1_leak_sound D0 (by change 0 < 8; norm_num) (by change ((8 : ℕ) : ℝ) ^ 2 = ((64 : ℕ) : ℝ); norm_num) cols vall qall c i j hij

end FiveAxioms.A8
