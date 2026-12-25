# X-REG proposal: FC-T1-s / FC-T3a-s per design seed (CX4)

Prepared by the agent 2026-12-25 for the author. Nothing here has been applied. `lean/WIP/**`, `comparator.json`,
`lean/lakefile.toml` and `tools/gates/protected.txt` are protected, and only the author edits them (via `tools/apply_xreg.sh`).

## What would be registered
The four FC-A4 instance theorems, already proved with standard axioms only (`results/explain/fc6-certs.txt`):

```lean
-- proposed lean/WIP/FC.lean (namespace FrozenX)
import FiveAxioms.FC.T0.EDef
import FiveAxioms.FC.T1.EDef
namespace FrozenX
theorem fc5_s0  (imax : ℕ) : FCDefs.FC5Stmt       W.θ0 W.V0 FiveAxioms.FC.T0.E0 imax := by sorry
theorem fc5m_s0 (imax : ℕ) : FCDefs.FC5MarginStmt W.θ0 W.V0 FiveAxioms.FC.T0.E0 imax := by sorry
theorem fc5_s1  (imax : ℕ) : FCDefs.FC5Stmt       W.θ1 W.V1 FiveAxioms.FC.T1.E1 imax := by sorry
theorem fc5m_s1 (imax : ℕ) : FCDefs.FC5MarginStmt W.θ1 W.V1 FiveAxioms.FC.T1.E1 imax := by sorry
end FrozenX
```
(Names are written schematically: the exact namespaces must be copied from `FC/T{s}/EInst.lean` and `FCDefs.lean`
when the file is created. The statements hold for every `imax`; FC-T1 at I* = 30 or 56 is the instance at that value.)

The solution side is `import FiveAxioms.FC.T0.EInst`, `import FiveAxioms.FC.T1.EInst` in `lean/SolutionX.lean`.

## Status (2026-12-25)
Option A chosen and applied (HA-008): the challenge imports `FC/T{s}/EDef.lean` (above). `allowNonModules = true` applied (HA-006).
The E_s files are pinned (HA-005). Remaining: create `lean/WIP/FC.lean` and the SolutionX imports and re-run `tools/apply_xreg.sh` (author only).

## The two original blockers (resolved)
1. **Challenge closure size.** `E_s := Es 64 θ_s V_s 8 D_s`, and `D_s` is defined in `FC/T{s}/EInst.lean` from data lists
   (AL, BE, SA, PV, …) whose modules sit inside the certificate tree. That file currently also imports ETab/GTab/PTab (the
   kernel certificates, about 380 generated files per seed). Comparator would then trust, and `protected.txt` would have to
   pin, the whole tree.
   - Option A (smaller, recommended): the agent splits `FC/T{s}/EInst.lean` into `FC/T{s}/EDef.lean` (the data-list
     modules plus `D_s` and `E_s`, no proofs) and `EInst.lean` (the instances). The challenge imports only `EDef`.
     This is a pure refactor of agent-owned files, and FC-A4's "protected, hash-pinned files" then means
     `FC/EInst.lean`, `FC/T{s}/EDef.lean` and the data modules it imports.
   - Option B: register as above and pin the whole tree.
2. **Build target.** The certificate trees are outside the default lake target (DECISIONS "FC6 imports and lake logs"):
   lake's module-system warnings blow up the build log. `allowNonModules = true` in `lean/lakefile.toml`
   (PENDING-HUMAN) removes that, after which `SolutionX` can import the instances through lake. Without it, the
   SolutionX build runs into the same log blowup.

## Not included
- `a0_l2b_56`: waits for CX3 (L2-B N = 56, about 150 CPU-h external).
- The A8 seed instances and `a0_l2b_30` are already in `lean/WIP/A8.lean`, `lean/WIP/L2B.lean` and `lean/SolutionX.lean`;
  re-running `tools/apply_xreg.sh` registers them (HA-004).
