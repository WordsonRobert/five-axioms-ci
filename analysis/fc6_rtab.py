"""FC6: certified R-atom tables of FC-DEF-E for seed s, atom (a, b, j), R1 = e0(b, j) + v1(a, i), i = max(j - 1, 0):
nPR = ||cent R1||, sR = sigma(R1) = sqrt(||cent R1||^2 / 64 + eps), nRa_k = ln0(R1) . al_k.
Exact form: cent R1(t) = Y + t W with t = 1 / sigma1(a, i) in [2^Q / hi, 2^Q / lo] (the V-table bracket), Y = X0 / 2^SS,
W = X1 / 2^sN, X0 = cent64(e0(b, j)) 2^.. + cent64(b1 Wv Wo) 2^.., X1 = cent64((g1 . cent64 e0(a, i)) Wv Wo) (stored per (a, i),
kernel-equal to its definition). Integer checks per atom: triangle inequality across the t interval brackets ||cent R1|| in
[nl, nh] / 2^Q, squaring brackets sigma(R1) in [sl, sh] / 2^Q, and corner checks bound nRa.
usage: FC_IV_LONG=1 fc6_rtab.py SEED"""
import os, sys
from fractions import Fraction
from math import ceil, isqrt
from pathlib import Path
import numpy as np
SEED = int(sys.argv[1]); APT, TPM = 16, 4
sys.argv = [sys.argv[0], str(SEED)]
exec(open("fc6_htab.py").read().split("# ---- semantic summary module")[0].split("atoms = [(x, j) for x in range(8) for j in range(T)]\nassert")[0])
atoms = [(x, j) for x in range(8) for j in range(T)]
APT, TPM = 16, 4                                           # after the exec'd prefix (which sets its own APT)
Q = 128
g1, b1 = w.ln[0]; sg1, sb1, sWv, sWo = need(g1), need(b1), need(w.Wv[0]), need(w.Wo[0])
G1, B1 = ints(g1, sg1), ints(b1, sb1); WV = [ints(rw, sWv) for rw in w.Wv[0]]; WO = [ints(rw, sWo) for rw in w.Wo[0]]
def vecmat(v, M): return [sum(v[a] * M[a][c] for a in range(64)) for c in range(64)]
def nsq(v): return sum(x * x for x in v)
Dn = 64 * 4096 * 2 ** (2 * SX)
sig = {}
for x, j in atoms:
    c = cent64(e0(x, j)); num = nsq(c) * 100000 + Dn
    s = isqrt(num * 2 ** (2 * Q) // (100000 * Dn)); sig[(x, j)] = (s, s + 1)
CC = cent64(vecmat(vecmat(B1, WV), WO)); sC = 6 + sb1 + sWv + sWo           # cent(b1 Wv Wo), scale 2^-sC
sE = 6 + SX; SS = max(sE, sC); sN = 6 + sg1 + 6 + SX + sWv + sWo
X1 = {a: cent64(vecmat(vecmat(had(G1, cent64(e0(*a))), WV), WO)) for a in atoms}
AL = cols["AL"]; SA = scl["AL"]
tR, tN, tA = tb["sR"], tb["nPR"], tb["nRa"]
SBs, SBn, SBa = need(tR["p"]), need(tN["p"]), need(tA["p"])
RS, RN, RA = (ceil(Fraction(*rat(t["r"])) * 2 ** s) for t, s in ((tR, SBs), (tN, SBn), (tA, SBa)))
D2 = 2 ** (2 * (SS + sN)); DL = 2 ** (SS + sN + SA)
ratoms = [(a, b, j) for a in range(8) for b in range(8) for j in range(T)]
data = []
for a, b, j in ratoms:
    i = max(j - 1, 0); lo, hi = sig[(a, i)]
    X0 = [e * 2 ** (SS - sE) + c * 2 ** (SS - sC) for e, c in zip(cent64(e0(b, j)), CC)]
    x1 = X1[(a, i)]
    Z = [hi * 2 ** sN * u + 2 ** (Q + SS) * v for u, v in zip(X0, x1)]; Zn = nsq(Z)
    wb = isqrt(nsq(x1) * 2 ** (2 * Q) // 2 ** (2 * sN)) + 1                  # ||W|| <= wb / 2^Q
    assert wb * wb * 2 ** (2 * sN) >= nsq(x1) * 2 ** (2 * Q)
    d = (hi - lo) * wb                                                      # delta * Wb = d / (lo hi)
    n0 = isqrt(Zn * lo * lo * 2 ** (2 * Q) // (lo * lo * hi * hi * D2))     # ~ n(tl) 2^Q
    nl = (n0 * lo * hi - 2 ** Q * d) // (lo * hi) - 1; nh = (n0 * lo * hi + 2 ** Q * d) // (lo * hi) + 2
    assert (nl * lo * hi + 2 ** Q * d) ** 2 * D2 <= Zn * lo * lo * 2 ** (2 * Q), (a, b, j)
    assert nh * lo * hi - 2 ** Q * d >= 0 and Zn * lo * lo * 2 ** (2 * Q) <= (nh * lo * hi - 2 ** Q * d) ** 2 * D2, (a, b, j)
    assert nl >= 0
    sl = isqrt((nl * nl * 100000 + 64 * 2 ** (2 * Q)) // (64 * 100000)); sh = isqrt((nh * nh * 100000 + 64 * 2 ** (2 * Q)) // (64 * 100000)) + 1
    assert sl * sl * 64 * 100000 <= nl * nl * 100000 + 64 * 2 ** (2 * Q) and nh * nh * 100000 + 64 * 2 ** (2 * Q) <= sh * sh * 64 * 100000
    assert 0 < sl <= sh
    pN = ints(np.array([tN["p"][a, b, j]]), SBn)[0]; pS = ints(np.array([tR["p"][a, b, j]]), SBs)[0]
    assert (pN - RN) * 2 ** Q <= nl * 2 ** SBn and nh * 2 ** SBn <= (pN + RN) * 2 ** Q, ("nPR", a, b, j)
    assert (pS - RS) * 2 ** Q <= sl * 2 ** SBs and sh * 2 ** SBs <= (pS + RS) * 2 ** Q, ("sR", a, b, j)
    pA = ints(tA["p"][a, b, j], SBa)
    for k in range(16):
        y, wv = dot(X0, AL[k]), dot(x1, AL[k])
        Lh = hi * 2 ** sN * y + 2 ** (Q + SS) * wv; Ll = lo * 2 ** sN * y + 2 ** (Q + SS) * wv      # L(tl) = Lh/(hi DL), L(th) = Ll/(lo DL)
        for L, h in ((Lh, hi), (Ll, lo)):
            for s in (sl, sh):
                assert abs(pA[k] * h * DL * s - L * 2 ** (Q + SBa)) <= RA * h * DL * s, ("nRa", a, b, j, k)
    data.append((nl, nh, sl, sh, wb))
print("R checks pass (Python, exact)", dict(SBs=SBs, SBn=SBn, SBa=SBa, rS=float(tR["r"]), rN=float(tN["r"]), rA=float(tA["r"])),
      "max bits", max(max(abs(v) for v in dd).bit_length() for dd in data))

# ---- emit Lean
def L(xs): return "[" + ", ".join(xs) + "]"
def LL(rows): return L([L([f"({v})" for v in rw]) for rw in rows])
def packer(vals_list):
    WBp = max(max(abs(v) for v in vs) for vs in vals_list).bit_length() + 2; OFFp = 1 << (WBp - 1)
    def pk(vs):
        n = 0
        for v in reversed(vs):
            n = (n << WBp) | (v + OFFp)
        return "0x%X" % n
    return WBp, OFFp, pk
HDR = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
WVT = [list(c) for c in zip(*WV)]; WOT = [list(c) for c in zip(*WO)]
dE, dC = SS - sE, SS - sC
recs = []
for (a, b, j), (nl, nh, sl, sh, wb) in zip(ratoms, data):
    pN = ints(np.array([tN["p"][a, b, j]]), SBn)[0]; pS = ints(np.array([tR["p"][a, b, j]]), SBs)[0]
    recs.append([nl, nh, sl, sh, wb, pS, pN] + list(ints(tA["p"][a, b, j], SBa)))
WBr, OFFr, pkr = packer(recs)
x1l = [X1[a] for a in atoms]; WBx, OFFx, pkx = packer(x1l)
rf = [f"import FiveAxioms.FC.T{SEED}.VFrames\nimport FiveAxioms.FC.RChk\n\n/-! FC6 R-atom frames, seed {SEED} (generated by analysis/fc6_rtab.py; do not edit). -/\n", HDR,
      f"namespace {ns}\nopen FiveAxioms.FC.Tab\n",
      f"noncomputable def WV1T : List (List ℤ) := {LL(WVT)}\nnoncomputable def WO1T : List (List ℤ) := {LL(WOT)}",
      "theorem WV1T_eq : WV1T = transposeL WV1 := by decide +kernel\ntheorem WO1T_eq : WO1T = transposeL WO1 := by decide +kernel",
      f"/-- `cent64(b1 Wv Wo)`, scale 2^-{sC}. -/\nnoncomputable def CC : List ℤ := {L([f'({v})' for v in CC])}",
      "theorem CC_ok : CC = cent64 (matvecL WO1T (matvecL WV1T B1)) := by decide +kernel",
      "/-- R atoms `(a, b, j)`, n = 504 a + 63 b + j. -/\ndef AR : List (ℕ × ℕ × ℕ) := (List.range 4032).map fun n => (n / 504, n / 63 % 8, n % 63)",
      f"def R_RS : ℤ := {RS}\ndef R_RN : ℤ := {RN}\ndef R_RA : ℤ := {RA}\ndef R_WB : ℕ := {WBr}\ndef R_OFF : ℤ := {OFFr}\ndef NX_WB : ℕ := {WBx}\ndef NX_OFF : ℤ := {OFFx}",
      f"end {ns}\n"]
wtx(OUT / "RFrames.lean", "\n".join(rf))
wtx(OUT / "NX_D.lean", f"import FiveAxioms.FC.T{SEED}.RFrames\n\n/-! FC6 x1 rows, seed {SEED} (generated). -/\n\n{HDR}\nnamespace {ns}\n"
    f"/-- packed `x1(x, j)` rows (atom n = (n / 63, n % 63)), scale 2^-{sN}. -/\nnoncomputable def NX : List ℕ := {L([pkx(v) for v in x1l])}\nend {ns}\n")
wtx(OUT / "R_D.lean", f"import FiveAxioms.FC.T{SEED}.NX_D\n\n/-! FC6 R-atom records, seed {SEED} (generated). -/\n\n{HDR}\nnamespace {ns}\n"
    f"/-- packed (nl, nh, sl, sh, wb, sR, nPR, nRa_0..15) per R atom. -/\nnoncomputable def RP : List ℕ := {L([pkr(r) for r in recs])}\nend {ns}\n")
mods = ["RFrames", "NX_D", "R_D"]
NAPT = 8
for ci, a0 in enumerate(range(0, len(atoms), NAPT * TPM)):
    md = f"NX_{ci}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.NX_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    for b0 in range(a0, min(a0 + NAPT * TPM, len(atoms)), NAPT):
        k = b0 // NAPT
        lines.append(f"theorem ok{k} : chkNX WV1T WO1T G1 e0 NX_WB NX_OFF ((AT.drop {k * NAPT}).take {NAPT}) ((NX.drop {k * NAPT}).take {NAPT}) = true := by\n  decide +kernel")
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
for ci, a0 in enumerate(range(0, len(ratoms), APT * TPM)):
    md = f"R_{ci}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.R_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    for b0 in range(a0, min(a0 + APT * TPM, len(ratoms)), APT):
        k = b0 // APT
        lines.append(f"theorem ok{k} : chkRAtoms {Q} {SX} {sN} {SS} {SA} {SBs} {SBn} {SBa} {dE} {dC} R_RS R_RN R_RA AL CC e0 SIG NX NX_WB NX_OFF R_WB R_OFF "
                     f"((AR.drop {k * APT}).take {APT}) ((RP.drop {k * APT}).take {APT}) = true := by\n  decide +kernel")
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
wtx(OUT / "rmodules.txt", "\n".join(mods) + "\n")
import json
json.dump(dict(Q=Q, sN=sN, SS=SS, SA=SA, SBs=SBs, SBn=SBn, SBa=SBa, dE=dE, dC=dC, sC=sC, sE=sE, RS=str(RS), RN=str(RN), RA=str(RA),
               rS=float(tR["r"]), rN=float(tN["r"]), rA=float(tA["r"]), WBr=WBr, WBx=WBx), open(RT / f"results/explain/fc6-rtab-s{SEED}.json", "w"), indent=1)
print("seed", SEED, "R modules", len(mods))

# ---- semantic summary module: σ(R1), ‖cent R1‖, ln0(R1)·al_k against θ for every atom
nxr = [f"NX_{a0 // (NAPT * TPM)}.ok{a0 // NAPT}" for a0 in range(0, len(atoms), NAPT)]
rr = [f"R_{a0 // (APT * TPM)}.ok{a0 // APT}" for a0 in range(0, len(ratoms), APT)]
rl = [f"import FiveAxioms.FC.RRow\nimport FiveAxioms.FC.T{SEED}.VTab\nimport FiveAxioms.FC.T{SEED}.R_D\n" +
      "\n".join(f"import FiveAxioms.FC.T{SEED}.{m}" for m in mods if m[:3] == "NX_" and m != "NX_D" or m[:2] == "R_" and m != "R_D") + "\n",
      f"/-! FC6 R-atom tables, seed {SEED}: for every (a, b, j), R1 = e0(b, j) + v1(a, j − 1) (`L2W.e0`, `L2W.v1`; j − 1 natural),\n"
      f"|nPR − ‖cent R1‖|, |sR − σ(R1)| and |nRa_k − ln0(R1) · al_k| are within their radii. -/\n",
      HDR, f"namespace {ns}\nopen FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab\n",
      f"/-- the layer-2 input of FC-DEF-E's R atoms. -/\nnoncomputable def R1θ (a b : Fin 8) (j : Fin 63) : Fin 64 → ℝ :=\n"
      f"  fun e => W.θ{SEED}.toL2W.e0 b j e + W.θ{SEED}.toL2W.v1 a ⟨j.val - 1, by omega⟩ e",
      f"/-- stored R-record entry `idx` of atom `n`, scale 2^-SB. -/\nnoncomputable def rv (n idx SB : ℕ) : ℝ := ((unpk R_WB R_OFF 23 (RP.getD n 0)).getD idx 0 : ℝ) / 2 ^ SB",
      f"""theorem NX_rows (n : ℕ) (hn : n < AT.length) :
    ∃ hP : n < NX.length, unpk NX_WB NX_OFF 64 NX[n] = cent64 (matvecL WO1T (matvecL WV1T (hadL G1 (cent64 (e0 (AT[n]'hn).1 (AT[n]'hn).2))))) := by
  obtain ⟨hP, h⟩ := zipAll_chunk _ AT NX {NAPT} {len(nxr)} (by simp [AT]) (by
    intro c hc
    interval_cases c
    exacts [{', '.join(nxr)}]) n hn
  simp only [beq_iff_eq] at h
  exact ⟨hP, h⟩""",
      f"""theorem R_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < RP.length, (match ((AR[n]'hn), RP[n]) with
      | (abj, p) => chkSig {SX} {Q} (cent64 (e0 abj.1 (abj.2.2 - 1))) (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 &&
        chkRCore {Q} {sN} {SS} {SA} {SBs} {SBn} {SBa} R_RS R_RN R_RA AL (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 (mkX0 {dE} {dC} CC (e0 abj.2.1 abj.2.2))
          (unpk NX_WB NX_OFF 64 (NX.getD (abj.1 * 63 + (abj.2.2 - 1)) 0))
          ((unpk R_WB R_OFF 23 p).getD 0 0) ((unpk R_WB R_OFF 23 p).getD 1 0) ((unpk R_WB R_OFF 23 p).getD 2 0)
          ((unpk R_WB R_OFF 23 p).getD 3 0) ((unpk R_WB R_OFF 23 p).getD 4 0) ((unpk R_WB R_OFF 23 p).getD 5 0)
          ((unpk R_WB R_OFF 23 p).getD 6 0) ((unpk R_WB R_OFF 23 p).drop 7)) = true :=
  zipAll_chunk _ AR RP {APT} {len(rr)} (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [{', '.join(rr)}]) n hn""",
      f"""/-- **R atoms certified** (radii sR {float(tR['r']):.3e}, nPR {float(tN['r']):.3e}, nRa {float(tA['r']):.3e}, each ≤ R_R*/2^SB). -/
theorem R_sound (a b : Fin 8) (j : Fin 63) :
    |rv (a.val * 504 + b.val * 63 + j.val) 6 {SBn} - X.nrm (cent (R1θ a b j))| ≤ (R_RN : ℝ) / 2 ^ {SBn} ∧
    |rv (a.val * 504 + b.val * 63 + j.val) 5 {SBs} - sig lnEps (R1θ a b j)| ≤ (R_RS : ℝ) / 2 ^ {SBs} ∧
    ∀ k : Fin 16, |rv (a.val * 504 + b.val * 63 + j.val) (7 + k.val) {SBa} -
      ∑ e : Fin 64, ln0 lnEps (R1θ a b j) e * colR AL {SA} k.val e| ≤ (R_RA : ℝ) / 2 ^ {SBa} := by
  set n := a.val * 504 + b.val * 63 + j.val with hn_def
  have hn : n < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
  obtain ⟨hP, h⟩ := R_rows n hn
  have hAR : (AR[n]'hn) = (a.val, b.val, j.val) := by
    simp only [AR, List.getElem_map, List.getElem_range]
    rw [show n / 504 = a.val by omega, show n / 63 % 8 = b.val by omega, show n % 63 = j.val by omega]
  simp only [hAR, Bool.and_eq_true] at h
  obtain ⟨hsig, hcore⟩ := h
  set i : Fin 63 := ⟨j.val - 1, by omega⟩ with hi_def
  set m := a.val * 63 + (j.val - 1) with hm_def
  have hm : m < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hNP, hNX⟩ := NX_rows m hm
  have hAT : (AT[m]'hm) = (a.val, j.val - 1) := by
    simp only [AT, List.getElem_map, List.getElem_range]
    rw [show m / 63 = a.val by omega, show m % 63 = j.val - 1 by omega]
  rw [hAT] at hNX
  rw [getD_eq NX 0 m hNP] at hcore
  have hr : ∀ idx, rv n idx = fun SB => ((unpk R_WB R_OFF 23 (RP[n]'hP)).getD idx 0 : ℝ) / 2 ^ SB := fun idx => by
    funext SB; simp only [rv, getD_eq RP 0 n hP]
  have := rrow_sound (e0 a.val (j.val - 1)) (e0 b.val j.val) G1 B1 CC _ WV1 WO1 WV1T WO1T AL
    {SX} {sg1} {sb1} {sWv} {sWo} {Q} {sN} {SS} {SA} {SBs} {SBn} {SBa} {dE} {dC} R_RS R_RN R_RA _ _ _ _ _ _ _ _ _ _
    (e0_len a i) (e0_len b j) G1_len B1_len WV1_len WO1_len WV1T_eq WO1T_eq CC_ok
    (by rw [hNX]) (by norm_num) (by norm_num) (by norm_num) hsig hcore
    _ _ (e0_lR a i) (e0_lR b j) _ _ g_lR b_lR _ _ Wv_eq Wo_eq
  obtain ⟨t1, t2, t3⟩ := this
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]; exact t1
  · rw [hr]; exact t2
  · intro k
    have hk : k.val < AL.length := by rw [AL_len]; exact k.isLt
    have hk' : k.val < ((unpk R_WB R_OFF 23 (RP[n]'hP)).drop 7).length := by simp only [List.length_drop, unpk_length]; omega
    have hlen : (AL[k.val]'hk).length = 64 := by rw [← getD_eq AL [] k.val hk]; exact VAL_col k
    have t := t3 k.val hk hk' hlen
    rw [hr]
    have e1 : ∀ h, ((unpk R_WB R_OFF 23 (RP[n]'hP)).drop 7)[k.val]'h = (unpk R_WB R_OFF 23 (RP[n]'hP)).getD (7 + k.val) 0 := by
      intro h; rw [List.getElem_drop, getD_eq _ 0 (7 + k.val) (by simp only [unpk_length]; omega)]
    have e2 : ∀ e : Fin 64, colR AL {SA} k.val e = lR (AL[k.val]'hk) {SA} e := fun e => by simp only [colR, lR, getD_eq AL [] k.val hk]
    rw [e1] at t; simp only [e2]; exact t
"""]
rl.append(f"end {ns}\n")
wtx(OUT / "RTab.lean", "\n".join(rl))
print("RTab written")
