import Challenge
import WIP.Explain
import WIP.A8
import WIP.L2B

/-! # X-REG challenge module (docs/XREG_REVIEW.md)

Comparator takes one challenge module. This one re-exports the frozen round-1–4 statements (`Challenge`, namespace `Frozen`) and
the agent-declared Locking-In / A8 / A10 statements (`WIP.Explain`, `WIP.A8`, `WIP.L2B`, namespace `FrozenX`, all `by sorry`).
Every module it imports transitively is part of the trusted base: they import only definitions and generated data
(`FiveAxioms.Defs`, `Softmax`, `ExplainDefs`, `L2BDefs`, `L2BCheck`, `A8/*/Data`, `L2B/Data` and its parts), never a proof of a
`FrozenX` statement. -/
