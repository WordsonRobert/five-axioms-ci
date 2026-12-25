import FiveAxioms.A8.Main
/-! The A8 instance statement exactly as declared (before proof) in `lean/WIP/A8.lean`, discharged by the proof. -/
open FiveAxioms
namespace FrozenX
theorem a0_layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - (A8.D0.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ A8.D0.θ.attn c i j := A8.a0_layer1_leak c i j hij
end FrozenX
