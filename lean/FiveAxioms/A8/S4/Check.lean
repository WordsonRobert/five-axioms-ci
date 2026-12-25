import FiveAxioms.A8.S4.Main
/-! The seed-4 statement exactly as declared before proof in `lean/WIP/A8.lean`, closed by the proof. -/
open FiveAxioms
namespace FrozenX
theorem a0s4_layer1_leak (c : Fin 63 → Fin 8) (i j : Fin 63) (hij : j.val + 1 = i.val) :
    1 - (A8.D4.lam (c j) (c i) i : ℝ) / 2 ^ 30 ≤ A8.D4.θ.attn c i j := A8.S4.layer1_leak c i j hij
end FrozenX
