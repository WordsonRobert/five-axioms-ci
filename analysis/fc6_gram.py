"""FC6: Gram (op-norm) certificates for the tail constants of FC-DEF-E, seed s (FC/OpNorm opnorm_of_cert, FC/GSem gram_sound).
  A:  (1/8) P g2 Wq2 Wk2^T g2 P - AL diag(SA) BE^T        c = s17c  = s17 * MARGIN   (float64, as frozen)
  V:  g2 Wv2 Wo2 P - PV diag(SV) QV^T                       c = sV17c
  1:  g1 Wv1 Wo1 P - UQ Q1^T      (UQ = U1[:, :16] S1[:16])  c = s117c
  qV, Q1 (64 x 16):  c = largest 2^-60-dyadic with c^2 <= orth = float64(1 + 1e-9)
Every matrix is built from the stored integer lists with the integer list operations of FC/MatL (mmT, trL, rowSc, colSc,
subSh), so the kernel's decide recomputes exactly these values. L: float Cholesky of c^2 I - X^T X - tau I rounded to 2^-SL;
the kernel checks diagonal dominance of M = c^2 I - X^T X - L L^T row by row (chkGramRow). All checks run here exactly first.
usage: FC_IV_LONG=1 fc6_gram.py SEED"""
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path
import numpy as np
SEED = int(sys.argv[1])
exec(open("fc6_htab.py").read().split("# ---- semantic summary module")[0].split("atoms = [(x, j) for x in range(8) for j in range(T)]\nassert")[0])
from fiveax.fc.twin_iv import MARGIN
SL, GRPT = 70, 16                     # Cholesky scale; Gram rows per theorem


def mmT(A, BT): return [[sum(x * y for x, y in zip(r, c)) for c in BT] for r in A]
def trL(n, M): return [[row[c] for row in M] for c in range(n)]
def rowSc(g, M): return [[x * v for v in row] for x, row in zip(g, M)]
def colSc(M, g): return [[v * x for v, x in zip(row, g)] for row in M]
def subSh(A, B, ea, eb): return [[x * 2 ** ea - y * 2 ** eb for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


P64 = [[63 if i == j else -1 for j in range(64)] for i in range(64)]
g1_ = w.ln[0][0]
scw = dict(Wq2=need(w.Wq[1]), Wk2=need(w.Wk[1]), Wv=need(w.Wv[0]), Wo=need(w.Wo[0]), g1=need(g1_))
WQ, WK = [ints(rw, scw["Wq2"]) for rw in w.Wq[1]], [ints(rw, scw["Wk2"]) for rw in w.Wk[1]]
WV1, WO1, G1 = [ints(rw, scw["Wv"]) for rw in w.Wv[0]], [ints(rw, scw["Wo"]) for rw in w.Wo[0]], ints(g1_, scw["g1"])
Q1f = np.linalg.svd(M1v)[2][:16].T
ssa, ssv, sq1 = need(sA), need(sV), need(Q1f)
SA, SV, Q1 = ints(sA, ssa), ints(sV, ssv), [ints(Q1f[:, k], sq1) for k in range(16)]
UQ = [[x * y for x in ints(np.asarray(U1_)[:, k], need(np.asarray(U1_)[:, :16]))] for k, y in enumerate(ints(np.asarray(S1_)[:16], need(np.asarray(S1_)[:16])))]
suq = need(np.asarray(U1_)[:, :16]) + need(np.asarray(S1_)[:16])
# cross-check UQ against the P frames (PFrames.UQ, scale 2^-121 for seed 0)
pf = (OUT / "PFrames.lean").read_text(); assert f"scale 2^-{suq}" in pf


def lin(nm, A0, sa, R, sr):
    """X = A0 (scale sa) - R (scale sr) at common scale; returns (X rows, scale, ea, eb)"""
    sx = max(sa, sr); return subSh(A0, R, sx - sa, sx - sr), sx, sx - sa, sx - sr


s2 = sc["g2"]
M2 = colSc(rowSc(G2, mmT(WQ, WK)), G2)
A0 = mmT(P64, trL(64, mmT(M2, P64))); sA0 = 6 + s2 + scw["Wq2"] + scw["Wk2"] + s2 + 6 + 3      # (1/8): +3
RA = mmT(colSc(trL(64, cols["AL"]), SA), trL(64, cols["BE"])); sRA = scl["AL"] + ssa + scl["BE"]
MVL = mmT(rowSc(G2, mmT(WV2, trL(64, WO2))), P64); sMV = s2 + sc["Wv2"] + sc["Wo2"] + 6
RV = mmT(colSc(trL(64, cols["PV"]), SV), trL(64, cols["QV"])); sRV = scl["PV"] + ssv + scl["QV"]
M1L = mmT(rowSc(G1, mmT(WV1, trL(64, WO1))), P64); sM1 = scw["g1"] + scw["Wv"] + scw["Wo"] + 6
R1 = mmT(trL(64, UQ), trL(64, Q1)); sR1 = suq + sq1
orth = Fraction(*np.float64(1 + 1e-9).as_integer_ratio())
cq = Fraction(isqrt(orth.numerator * 2 ** 120 // orth.denominator), 2 ** 60); assert cq * cq <= orth
cases = {}
for nm, (A, sa, R, sr, c) in dict(A=(A0, sA0, RA, sRA, s17 * MARGIN), V=(MVL, sMV, RV, sRV, sV17 * MARGIN),
                                  **{"1": (M1L, sM1, R1, sR1, S1_[16] * MARGIN)}).items():
    X, sx, ea, eb = lin(nm, A, sa, R, sr)
    cases[nm] = dict(XT=trL(64, X), sx=sx, ea=ea, eb=eb, sa=sa, sr=sr, c=Fraction(*np.float64(c).as_integer_ratio()), n=64)
cases["QV"] = dict(XT=cols["QV"], sx=scl["QV"], c=cq, n=16)
cases["Q1"] = dict(XT=Q1, sx=sq1, c=cq, n=16)
assert all(Fraction(float(cases[k]["c"])) == cases[k]["c"] for k in "AV1")
assert float(cases["A"]["c"]) == tbv.s17c and float(cases["V"]["c"]) == tbv.sV17c and float(cases["1"]["c"]) == tbv.s117c


def gram(nm, d):
    XT, sx, c, n = d["XT"], d["sx"], d["c"], d["n"]
    sc_ = c.denominator.bit_length() - 1; assert c.denominator == 2 ** sc_; cI = c.numerator
    S2 = max(2 * sx, 2 * sc_, 2 * SL); e1, e2, e3 = S2 - 2 * sc_, S2 - 2 * sx, S2 - 2 * SL
    G = [[sum(x * y for x, y in zip(XT[i], XT[j])) for j in range(n)] for i in range(n)]
    K = np.array([[float(Fraction((cI * cI * 2 ** e1 if i == j else 0) - G[i][j] * 2 ** e2, 2 ** S2)) for j in range(n)] for i in range(n)])
    tau = np.linalg.eigvalsh(K)[0] / 2; assert tau > 0, nm
    Lf = np.linalg.cholesky(K - tau * np.eye(n)); LI = [[int(round(v * 2 ** SL)) for v in r] for r in Lf]
    for i in range(n):
        row = [(cI * cI * 2 ** e1 if i == j else 0) - G[i][j] * 2 ** e2 - sum(x * y for x, y in zip(LI[i], LI[j])) * 2 ** e3 for j in range(n)]
        assert sum(abs(x) for x in row) <= 2 * row[i], (nm, i)
    d.update(L=LI, cI=cI, sc=sc_, S2=S2, e1=e1, e2=e2, e3=e3, tau=float(tau))
    print(nm, "c", float(c), "sx", sx, "tau", tau, "Gram rows dominant (exact)")


for nm, d in cases.items():
    gram(nm, d)

# ---- stored intermediates (row-checked by the kernel)
Y1A = mmT(WQ, WK); M2c = colSc(rowSc(G2, Y1A), G2); ZA = mmT(P64, M2c)
assert mmT(P64, ZA) == A0
Y1V = mmT(WV2, trL(64, WO2)); Y11 = mmT(WV1, trL(64, WO1))
assert mmT(rowSc(G2, Y1V), P64) == MVL and mmT(rowSc(G1, Y11), P64) == M1L
XR = {nm: trL(64, cases[nm]["XT"]) for nm in "AV1"}           # rows of X
for nm in "AV1":
    assert trL(64, XR[nm]) == cases[nm]["XT"]

# ---- Lean emission
HD = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
gD = f"FiveAxioms.A8.D{SEED}_gI"
fr = [f"import FiveAxioms.FC.GChk\nimport FiveAxioms.FC.MatL\nimport FiveAxioms.FC.T{SEED}.PFrames\n\n"
      f"/-! FC6 Gram certificate data, seed {SEED} (generated by analysis/fc6_gram.py; do not edit). -/\n", HD,
      f"namespace {ns}\nopen FiveAxioms.FC.Tab\n",
      f"/-- stored singular values sA, scale 2^-{ssa}. -/\nnoncomputable def SA : List ℤ := {L([f'({v})' for v in SA])}\n",
      f"/-- stored singular values sV, scale 2^-{ssv}. -/\nnoncomputable def SV : List ℤ := {L([f'({v})' for v in SV])}\n",
      f"/-- stored Q1 columns, scale 2^-{sq1}. -/\nnoncomputable def Q1 : List (List ℤ) := {LL(Q1)}\n",
      f"/-- `Wq2 Wk2ᵀ` (rows). -/\nnoncomputable def Y1A : List (List ℤ) := {LL(Y1A)}\n",
      f"/-- `P (g2 Wq2 Wk2ᵀ g2)ᵀ` (rows). -/\nnoncomputable def ZA : List (List ℤ) := {LL(ZA)}\n",
      f"/-- `Wv2 Wo2` (rows). -/\nnoncomputable def Y1V : List (List ℤ) := {LL(Y1V)}\n",
      f"/-- `Wv1 Wo1` (rows). -/\nnoncomputable def Y11 : List (List ℤ) := {LL(Y11)}\n"]
for nm, d in cases.items():
    if nm in "AV1":
        fr.append(f"/-- rows of the tail matrix X_{nm}, scale 2^-{d['sx']}. -/\nnoncomputable def X{nm}r : List (List ℤ) := {LL(XR[nm])}\n")
        fr.append(f"/-- columns of X_{nm}. -/\nnoncomputable def X{nm} : List (List ℤ) := trL 64 X{nm}r\n")
    fr.append(f"/-- Cholesky factor of the Gram certificate {nm}, scale 2^-{SL}. -/\nnoncomputable def L{nm} : List (List ℤ) := {LL(d['L'])}\n")
    fr.append(f"def c{nm} : ℤ := {d['cI']}\n")
fr.append(f"end {ns}\n")
wtx(OUT / "GFrames.lean", "\n".join(fr))
rexpr = dict(
    Y1A=f"mmT {Wn}_Wq2 {Wn}_Wk2", ZA=f"mmT P64 (colSc (rowSc {Wn}_g2 Y1A) {Wn}_g2)",
    XAr=f"subSh (mmT P64 ZA) (mmT (colSc (trL 64 AL) SA) (trL 64 BE)) {cases['A']['ea']} {cases['A']['eb']}",
    Y1V=f"mmT {Wn}_Wv2 (trL 64 {Wn}_Wo2)",
    XVr=f"subSh (mmT (rowSc {Wn}_g2 Y1V) P64) (mmT (colSc (trL 64 PV) SV) (trL 64 QV)) {cases['V']['ea']} {cases['V']['eb']}",
    Y11=f"mmT {Wn}_Wv (trL 64 {Wn}_Wo)",
    X1r=f"subSh (mmT (rowSc {gD} Y11) P64) (mmT (trL 64 UQ) (trL 64 Q1)) {cases['1']['ea']} {cases['1']['eb']}")
RPM = 32
mods = []
def emit(md, title, thms):
    mods.append(md)
    wtx(OUT / f"{md}.lean", f"import {ns}.GFrames\n\n/-! FC6 {title}, seed {SEED} (generated). -/\n\n{HD}\nnamespace {ns}\nopen FiveAxioms.FC.Tab\n\n" + "\n".join(thms) + f"\nend {ns}\n")
for nm, ex in rexpr.items():
    for k in range(64 // RPM):
        emit(f"GR_{nm}_{k}", f"row identities of {nm}, rows {RPM * k}..{RPM * k + RPM - 1}",
             [f"theorem {nm}_row_{i} : {nm}.getD {i} [] = ({ex}).getD {i} [] := by decide +kernel" for i in range(RPM * k, RPM * k + RPM)])
for nm, d in cases.items():
    n = d["n"]; X = f"X{nm}" if nm in "AV1" else nm
    for k in range((n + RPM - 1) // RPM):
        emit(f"G{nm}_{k}", f"Gram rows {nm}, block {k}",
             [f"theorem G{nm}_row_{i} : chkGramRow {X} L{nm} c{nm} {d['e1']} {d['e2']} {d['e3']} {n} {i} = true := by decide +kernel"
              for i in range(RPM * k, min(n, RPM * k + RPM))])
(OUT / "gmodules.txt").write_text("\n".join(["GFrames"] + mods) + "\n")
print("seed", SEED, "G modules", len(mods) + 1)

# ---- assembly module GTab
th = f"W.θ{SEED}"
def rowsEq(nm, ex):
    return (f"theorem {nm}_eq : {nm} = {ex} :=\n  list_ext_rows _ _ 64 (by decide +kernel) (by simp [mmT, subSh, List.length_zipWith]; decide +kernel) (fun i hi => by\n"
            f"    interval_cases i\n    exacts [{', '.join(f'{nm}_row_{i}' for i in range(64))}])\n")
def rowsG(nm, n):
    return (f"theorem G{nm}_rows : ∀ i : Fin {n}, chkGramRow {('X' + nm) if nm in 'AV1' else nm} L{nm} c{nm} {cases[nm]['e1']} {cases[nm]['e2']} {cases[nm]['e3']} {n} i.val = true := by\n"
            f"  intro i; fin_cases i\n  exacts [{', '.join(f'G{nm}_row_{i}' for i in range(n))}]\n")
on, od = orth.numerator, orth.denominator.bit_length() - 1
gl = [f"import {ns}.{m}" for m in mods] + [f"import FiveAxioms.FC.GAlg\n\n/-! FC6 Gram certificates, seed {SEED} (generated by analysis/fc6_gram.py; do not edit). -/\n", HD,
      f"namespace {ns}\nopen FiveAxioms.FC.Tab FiveAxioms.X Matrix\n",
      f"theorem shpW (L : List (List ℤ)) (h1 : L.length = 64) (h2 : ∀ i : Fin 64, (L.getD i.val []).length = 64) : shp 64 64 L := ⟨h1, h2⟩\n"]
for nm, ex in rexpr.items():
    gl.append(rowsEq(nm, ex))
for nm, d in cases.items():
    gl.append(rowsG(nm, d["n"]))
dA, dV, d1 = cases["A"], cases["V"], cases["1"]
gl.append(f"""theorem g1_eq (e : Fin 64) : {th}.toL2W.toL1W.g e = ({gD}.getD e.val 0 : ℚ) / 2 ^ {scw['g1']} := by
  simp only [{th}, FiveAxioms.A8.D{SEED}, L1Data.θ]

/-- **Gram certificate A**: the score-gap tail of FC-DEF-E. -/
theorem gramA (v : Fin 64 → ℝ) :
    X.nrm (fun k => ∑ j, (A0m {th}.toL2W - toM 64 16 (trL 64 AL) {scl['AL']} * Matrix.diagonal (toV 16 SA {ssa}) *
      (toM 64 16 (trL 64 BE) {scl['BE']})ᵀ) k j * v j) ≤ ((cA : ℝ) / 2 ^ {dA['sc']}) * X.nrm v :=
  certA {th}.toL2W {Wn}_Wq2 {Wn}_Wk2 Y1A ZA XAr LA AL BE {Wn}_g2 SA cA {scw['Wq2']} {scw['Wk2']} {s2} {scl['AL']} {scl['BE']} {ssa} {dA['sx']} {dA['sc']} {SL} {dA['S2']} {dA['e1']} {dA['e2']} {dA['e3']} {dA['ea']} {dA['eb']}
    rfl rfl (fun _ => rfl) (shpW _ (by decide +kernel) (by decide +kernel)) (shpW _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) Y1A_eq ZA_eq XAr_eq (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by decide) GA_rows v

/-- **Gram certificate V**: the value tail. -/
theorem gramV (v : Fin 64 → ℝ) :
    X.nrm (fun k => ∑ j, (MVm {th} - toM 64 16 (colSc (trL 64 PV) SV) {scl['PV'] + ssv} * (toM 64 16 (trL 64 QV) {scl['QV']})ᵀ) k j * v j) ≤
      ((cV : ℝ) / 2 ^ {dV['sc']}) * X.nrm v :=
  certMV {Wn}_Wv2 {Wn}_Wo2 Y1V XVr LV (colSc (trL 64 PV) SV) (trL 64 QV) {Wn}_g2 cV _ _ _ {sc['Wv2']} {sc['Wo2']} {s2} {scl['PV'] + ssv} {scl['QV']} {dV['sx']} {dV['sc']} {SL} {dV['S2']} {dV['e1']} {dV['e2']} {dV['e3']} {dV['ea']} {dV['eb']}
    rfl rfl (fun _ => rfl) (shpW _ (by decide +kernel) (by decide +kernel)) (shpW _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    (colSc_shp (by decide +kernel) (trL_shp ⟨by decide +kernel, by decide +kernel⟩)) (trL_shp ⟨by decide +kernel, by decide +kernel⟩) Y1V_eq XVr_eq (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by decide) GV_rows v

/-- **Gram certificate 1**: the layer-1 value tail. -/
theorem gram1 (v : Fin 64 → ℝ) :
    X.nrm (fun k => ∑ j, (M1m {th}.toL2W - toM 64 16 (trL 64 UQ) {suq} * (toM 64 16 (trL 64 Q1) {sq1})ᵀ) k j * v j) ≤
      ((c1 : ℝ) / 2 ^ {d1['sc']}) * X.nrm v :=
  certMV {Wn}_Wv {Wn}_Wo Y11 X1r L1 (trL 64 UQ) (trL 64 Q1) {gD} c1 _ _ _ {scw['Wv']} {scw['Wo']} {scw['g1']} {suq} {sq1} {d1['sx']} {d1['sc']} {SL} {d1['S2']} {d1['e1']} {d1['e2']} {d1['e3']} {d1['ea']} {d1['eb']}
    rfl rfl g1_eq (shpW _ (by decide +kernel) (by decide +kernel)) (shpW _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    (trL_shp ⟨by decide +kernel, by decide +kernel⟩) (trL_shp ⟨by decide +kernel, by decide +kernel⟩) Y11_eq X1r_eq (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by decide) G1_rows v

/-- the orthogonality constant `float64(1 + 1e-9)`, exactly. -/
noncomputable def orthC : ℝ := ({on} : ℝ) / 2 ^ {od}
""")
for nm in ("QV", "Q1"):
    d = cases[nm]
    gl.append(f"""/-- **Gram certificate {nm}**: `‖{nm} v‖ ≤ √orth ‖v‖`. -/
theorem gram{nm} (v : Fin 16 → ℝ) : X.nrm (fun k => ∑ j, (toM 16 64 {nm} {d['sx']})ᵀ k j * v j) ≤ Real.sqrt orthC * X.nrm v :=
  certQ {nm} L{nm} c{nm} {d['sx']} {d['sc']} {SL} {d['S2']} {d['e1']} {d['e2']} {d['e3']} orthC ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by simp only [orthC, c{nm}]; norm_num) G{nm}_rows v
""")
gl.append(f"end {ns}\n")
wtx(OUT / "GTab.lean", "\n".join(gl))
print("GTab written")
