import Solution
import FiveAxioms.ExplainCheck
import FiveAxioms.A8.Check
import FiveAxioms.A8.S1.Check
import FiveAxioms.A8.S2.Check
import FiveAxioms.A8.S3.Check
import FiveAxioms.A8.S4.Check
import FiveAxioms.L2B.Check

/-! # X-REG solution module (docs/XREG_REVIEW.md)

Proves every name of `WIP.ChallengeX` that `comparator.json` lists: `Frozen.*` in `Solution`, the 22 generic `FrozenX.*` in
`ExplainCheck`, the five A8 seed theorems in `A8/Check`, `A8/S{1..4}/Check`, and `FrozenX.a0_l2b_30` in `L2B/Check`
(kernel run complete 2026-12-24; re-running tools/apply_xreg.sh registers that name). -/
