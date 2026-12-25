"""FC7 pilot: one Kronecker stage `vmI u θ0.Wq` (atom (0,0) of seed 0), proved in the kernel.

Writes a Lean file (default lean/.lake/FC7PilotStage.lean; outside the build) that proves
`∀ f, vmI u W.θ0.Wq f = q1 f` via `chkVm_sound`. Check it with `lake env lean <file>`."""
import sys; sys.path.insert(0,'.')
from pathlib import Path
from fiveax.fc import e_mirror as M
th,V=M.load_theta0(); P=64
L=M.lnI(P, M.e0I(P,th,0,0)); u=M.ellI(P, th.g, th.b, L.n); q1=M.vmI(u, M.qmat(th.Wq))
Wq=M.l2(Path('lean/FiveAxioms/A8/Data.lean'),'D0_qI')
w=200; B=2**w; n=64; C=2**90; Cp=2**90
assert n*n*C*Cp<B
pos=lambda x:max(x,0); neg=lambda x:max(-x,0)
def pack(ds):
    assert all(0<=d<=C for d in ds); return sum(d<<(w*k) for k,d in enumerate(ds))
def ivpack(v):
    return [pack([pos(I[0]) for I in v]),pack([neg(I[0]) for I in v]),pack([pos(I[1]) for I in v]),pack([neg(I[1]) for I in v])]
U=ivpack(u); O=ivpack(q1)
PL=[pack([pos(Wq[n-1-j][f]) for j in range(n)]) for f in range(n)]
QL=[pack([neg(Wq[n-1-j][f]) for j in range(n)]) for f in range(n)]
out=f"""import FiveAxioms.FC.KVec
import FiveAxioms.FC.W0
open FiveAxioms FiveAxioms.X FiveAxioms.FC FiveAxioms.FC.Ev FiveAxioms.FC.Tab FiveAxioms.FC.Kr
set_option maxRecDepth 100000
namespace Pilot6
set_option profiler true
set_option profiler.threshold 50
abbrev KB : ℕ := 2 ^ {w}
abbrev KC : ℕ := 2 ^ 90
def U1 : ℕ := {U[0]}
def U2 : ℕ := {U[1]}
def U3 : ℕ := {U[2]}
def U4 : ℕ := {U[3]}
def O1 : ℕ := {O[0]}
def O2 : ℕ := {O[1]}
def O3 : ℕ := {O[2]}
def O4 : ℕ := {O[3]}
def PLl : List ℕ := [{', '.join(map(str,PL))}]
def QLl : List ℕ := [{', '.join(map(str,QL))}]
def PLf (f : ℕ) : ℕ := PLl.getD f 0
def QLf (f : ℕ) : ℕ := QLl.getD f 0
theorem hWq : ∀ a f : Fin 64, (A8.D0_qI.getD a.val []).getD f.val 0 = wP KB 64 (PLf f.val) (QLf f.val) a.val := by decide +kernel
theorem hU : pbB KB 64 KC U1 = true ∧ pbB KB 64 KC U2 = true ∧ pbB KB 64 KC U3 = true ∧ pbB KB 64 KC U4 = true := by decide +kernel
theorem hchk : chkVm KB 64 KC 36 U1 U2 U3 U4 PLf QLf O1 O2 O3 O4 64 = true := by decide +kernel
theorem hCB : 64 * 64 * KC * KC < KB := by decide +kernel
theorem stage (f : Fin 64) : vmI (fun e : Fin 64 => ivP KB U1 U2 U3 U4 e) W.θ0.Wq f = ivP KB O1 O2 O3 O4 f := by
  have e : (fun a : Fin 64 => W.θ0.Wq a f) = fun k : Fin 64 => (wP KB 64 (PLf f.val) (QLf f.val) k : ℚ) / 2 ^ 36 := by
    funext a
    show ((A8.D0_qI.getD a.val []).getD f.val 0 : ℚ) / 2 ^ 36 = _
    rw [hWq a f]
  simp only [vmI]; rw [e]
  exact chkVm_sound KB 64 KC KC 36 U1 U2 U3 U4 PLf QLf O1 O2 O3 O4 (Nat.one_le_two_pow) hCB
    (pbB_sound hU.1) (pbB_sound hU.2.1) (pbB_sound hU.2.2.1) (pbB_sound hU.2.2.2) 64 hchk f f.2
end Pilot6
#print axioms Pilot6.stage
"""
import os; dst = os.environ.get('FC7_PILOT_OUT', 'lean/.lake/FC7PilotStage.lean'); open(dst, 'w').write(out)
print(len(out))
