import FiveAxioms.Explain
import FiveAxioms.A8.S2.Cols
import FiveAxioms.A8.S2.V0
import FiveAxioms.A8.S2.V1
import FiveAxioms.A8.S2.V2
import FiveAxioms.A8.S2.V3
import FiveAxioms.A8.S2.V4
import FiveAxioms.A8.S2.V5
import FiveAxioms.A8.S2.V6
import FiveAxioms.A8.S2.V7
import FiveAxioms.A8.S2.Q0
import FiveAxioms.A8.S2.Q1
import FiveAxioms.A8.S2.Q2
import FiveAxioms.A8.S2.Q3
import FiveAxioms.A8.S2.Q4
import FiveAxioms.A8.S2.Q5
import FiveAxioms.A8.S2.Q6
import FiveAxioms.A8.S2.Q7
/-! A8 on A0 seed 2 (A9 step 2): all-contexts layer-1 previous-token theorem. -/
open FiveAxioms FiveAxioms.A8
namespace FiveAxioms.A8.S2

theorem vall (t : Fin 8) : ∀ k, D2.chkVec t k = true := by
  fin_cases t
  · exact vec0
  · exact vec1
  · exact vec2
  · exact vec3
  · exact vec4
  · exact vec5
  · exact vec6
  · exact vec7

theorem qall (b : Fin 8) : ∀ i, D2.chkQuery b i = true := by
  fin_cases b
  · exact qb0
  · exact qb1
  · exact qb2
  · exact qb3
  · exact qb4
  · exact qb5
  · exact qb6
  · exact qb7

theorem layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - (D2.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ D2.θ.attn c i j :=
  ProvedX.l1_leak_sound D2 (by change 0 < 8; norm_num) (by change ((8 : ℕ) : ℝ) ^ 2 = ((64 : ℕ) : ℝ); norm_num) cols vall qall c i j hij

end FiveAxioms.A8.S2
