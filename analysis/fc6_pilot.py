"""FC6 pilot: emit one H-table family (H_al, seed 0) as exact integers, for a decide +kernel cost measurement.
usage: fc6_pilot.py OUT.lean NATOMS"""
import sys
import numpy as np
OUT, NAT = sys.argv[1], int(sys.argv[2])
sys.argv = [sys.argv[0], "0", "1", "M2"]
import os; os.environ["FC_ER_RANK"] = "16"
exec(open("fc2_m2.py").read().split("X = universe.corpus")[0])
from fiveax.fc import twin_iv as ti, dsl_tables as dt
tbv = ti.Tables(w, R, T, qM, Er, al, be, sA, pV, sV, qV, U1_, S1_, np.linalg.svd(M1v)[2][:16].T, s17, sV17, S1_[16], r, Vproj)
tb = dt.build(tbv, sV, sA)
H = tb["H_al"]; p, rad = H["p"], H["r"]


def need(a):                            # smallest s with a * 2^s integral for every entry
    return max(max(0, -(int(np.frexp(x)[1]) - 53)) for x in np.asarray(a, dtype=np.float64).ravel() if x != 0)


def sc(a, s):
    v = [int(x * 2 ** s) if False else (lambda fr: fr[0] * 2 ** s // fr[1])(float(x).as_integer_ratio()) for x in np.asarray(a, dtype=np.float64).ravel()]
    for x, iv_ in zip(np.asarray(a, dtype=np.float64).ravel(), v):
        n, dd = float(x).as_integer_ratio(); assert (n * 2 ** s) % dd == 0
    return v


e0 = (w.E[:, None, :] + w.P[None, :T])   # [8, 63, 64]
atoms = [(x, j) for x in range(8) for j in range(T)][:NAT]
SE = max(need(e0[x, j]) for x, j in atoms); SA = need(al); SPV = max(need(p[x, j]) for x, j in atoms)
L = ["import FiveAxioms.FC.Tail", "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "namespace FiveAxioms.FC.Pilot", ""]
WB = 1 + max(max(abs(v) for v in sc(al[:, k], SA)).bit_length() for k in range(al.shape[1]))
WB = max(WB, 1 + max(max(abs(v) for v in sc(e0[x, j], SE)).bit_length() for x, j in atoms))
WB = max(WB, 1 + max(max(abs(v) for v in sc(p[x, j], SPV)).bit_length() for x, j in atoms)) + 1
OFF = 1 << (WB - 1)


def pk(vs):                              # little-endian slots of WB bits, each v + OFF in [0, 2^WB)
    n = 0
    for v in reversed(vs):
        assert 0 <= v + OFF < (1 << WB); n = (n << WB) | (v + OFF)
    return "0x%X" % n


L.append(f"def WB : ℕ := {WB}")
L.append(f"def OFF : ℤ := {OFF}")
L.append("def AL : List ℕ := [" + ", ".join(pk(sc(al[:, k], SA)) for k in range(al.shape[1])) + "]")
L.append("def E0 : List ℕ := [" + ", ".join(pk(sc(e0[x, j], SE)) for x, j in atoms) + "]")
L.append("def HP : List ℕ := [" + ", ".join(pk(sc(p[x, j], SPV)) for x, j in atoms) + "]")
from fractions import Fraction as Fr
A = 64 * 2 ** (SE + SA); B = 2 ** SPV
RADN = int(np.ceil(Fr(float(rad)) * A * B))
L.append(f"def A : ℤ := {A}")
L.append(f"def B : ℤ := {B}")
L.append(f"def RADN : ℤ := {RADN}")
L.append("""
def unpk : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, n => (((n % 2 ^ WB : ℕ) : ℤ) - OFF) :: unpk k (n / 2 ^ WB)
def lsum (l : List ℤ) : ℤ := l.foldl (· + ·) 0
def dotL (a b : List ℤ) : ℤ := lsum (List.zipWith (· * ·) a b)
/-- N = (64·cent e0)·al_k at scale 2^(SE+SA); value N/A. Table p at scale 2^SPV, value p/B. Check |p/B − N/A| ≤ r. -/
def chkAtom (e' : ℕ) (hp' : ℕ) : Bool :=
  let e := unpk 64 e'
  let hp := unpk 16 hp'
  let s := lsum e
  let c := e.map (fun v => 64 * v - s)
  ((AL.map (unpk 64)).zip hp).all fun (col, pv) => decide (|pv * A - dotL c col * B| ≤ RADN)
def chkRange (a n : ℕ) : Bool := ((E0.drop a).take n).zip ((HP.drop a).take n) |>.all fun (e, hp) => chkAtom e hp
""")
CH = int(os.environ.get("FC6_CH", "16"))
for k in range(0, len(atoms), CH):
    L.append(f"theorem pilot_ok_{k} : chkRange {k} {CH} = true := by decide +kernel")
L.append("end FiveAxioms.FC.Pilot")
open(OUT, "w").write("\n".join(L) + "\n")
print("atoms", len(atoms), "radius", rad, "scales", SE, SA, SPV)
