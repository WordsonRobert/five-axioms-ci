import FiveAxioms.L2B.Main
/-! The A10 L2-B instance statement exactly as declared (before proof) in `lean/WIP/L2B.lean`, discharged by the proof.
Only the amended statement `a0_l2b_30` (AMENDMENT-REQUEST L2B-N) is proved; `a0_l2b` (N = 56) is BLOCKED(cost), AMENDED-PENDING. -/
open FiveAxioms
namespace FrozenX
theorem a0_l2b_30 : X.L2Stmt L2B.D0.θ A8.D0.lam L2B.D0.dhat 30 := L2B.K.a0_l2b_30
end FrozenX
