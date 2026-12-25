"""FC6: certified nEt2 table of FC-DEF-E for seed s. nEt2(a, b, i) = ||g2 . Wk2 (Q2 - q_tok - q_pos - Er)||, i.e. ||Z M|| with
Z the double-centred ln0(R1) grid (b2 cancels) and M = diag(g2) Wq2 / 8 (I - V V^T) Wk2^T diag(g2) (exact dyadic, column c stored).
Pass 1 (kernel, as the R tables): y(a, b, i)_c = ln0(R1) . M_c within RY / 2^SBy (corner checks, reusing chkRCore with AL := M).
Pass 2 (kernel): exact integer means, Zhat = 4032 y - 8 S_b - 63 S_i + S_all, and a sqrt bracket against the frozen nEt2 radius.
usage: FC_IV_LONG=1 fc6_etab.py SEED"""
import os, sys
from fractions import Fraction
from math import ceil, isqrt
from pathlib import Path
import numpy as np
SEED = int(sys.argv[1])
sys.argv = [sys.argv[0], str(SEED)]
src = open("fc6_rtab.py").read()
exec(src.split("ratoms = [(a, b, j)")[0].split('"""', 2)[2])
g2, b2 = w.ln[1]; sg2, sWq, sWk, sVp = need(g2), need(w.Wq[1]), need(w.Wk[1]), need(Vproj)
G2 = ints(g2, sg2); WQ = [ints(rw, sWq) for rw in w.Wq[1]]; WK = [ints(rw, sWk) for rw in w.Wk[1]]; VP = [ints(rw, sVp) for rw in Vproj]
assert len(VP) == 64 and len(VP[0]) == 16
def matvec(Mx, v): return [sum(a * b for a, b in zip(rw, v)) for rw in Mx]
VPT = [list(c) for c in zip(*VP)]
# column c of M: g2 . (Wq (Pv (g2_c Wk[c, :]))) / 8, Pv w = w - Vp (Vp^T w); integer scale bookkeeping
SPV = 2 * sVp                                     # Pv w = (w 2^SPV - Vp Vp^T w) / 2^SPV
MC = []
for c in range(64):
    wv = [G2[c] * x for x in WK[c]]                                  # scale sg2 + sWk
    u = [x * 2 ** SPV - y for x, y in zip(wv, matvec(VP, matvec(VPT, wv)))]   # scale sg2 + sWk + SPV
    MC.append([G2[e] * z for e, z in zip(range(64), matvec(WQ, u))])          # scale sg2 + sWq + sg2 + sWk + SPV + 3
SM = 2 * sg2 + sWq + sWk + SPV + 3
# float sanity against the twin's M
Mf = np.array([[float(Fraction(MC[c][e], 2 ** SM)) for c in range(64)] for e in range(64)])
Pv = np.eye(64) - Vproj.astype(float) @ Vproj.astype(float).T
Mt = np.diag(g2.astype(float)) @ w.Wq[1].astype(float) / 8 @ Pv @ w.Wk[1].astype(float).T @ np.diag(g2.astype(float))
print("M check", np.abs(Mf - Mt).max(), np.abs(Mt).max(), "SM", SM, "M bits", max(abs(v) for cc in MC for v in cc).bit_length())
SMT = 80                                          # M~ = M rounded to 2^-80 (entrywise |M - M~| <= 2^-81, checked by the kernel)
MT = [[(2 * v * 2 ** SMT + 2 ** SM) // (2 * 2 ** SM) for v in col] for col in MC]
for col, ct in zip(MC, MT):
    for v, t in zip(col, ct):
        assert abs(t * 2 ** SM - v * 2 ** SMT) * 2 <= 2 ** SM
tE = tb["nEt2"]; SBe = need(tE["p"]); RE = ceil(Fraction(*rat(tE["r"])) * 2 ** SBe)
print("nEt2 radius", float(tE["r"]), "SBe", SBe, "max p", float(np.max(tE["p"])))
SBy = 110; DLy = 2 ** (SS + sN + SMT)
ratoms = [(a, b, j) for a in range(8) for b in range(8) for j in range(T)]
Yc = {}; RYmax = 0; rdat = {}
for a, b, j in ratoms:
    i = max(j - 1, 0); lo, hi = sig[(a, i)]
    X0 = [e * 2 ** (SS - sE) + c * 2 ** (SS - sC) for e, c in zip(cent64(e0(b, j)), CC)]
    x1 = X1[(a, i)]
    Zv = [hi * 2 ** sN * u + 2 ** (Q + SS) * v for u, v in zip(X0, x1)]; Zn = nsq(Zv)
    wb = isqrt(nsq(x1) * 2 ** (2 * Q) // 2 ** (2 * sN)) + 1; d = (hi - lo) * wb
    n0 = isqrt(Zn * lo * lo * 2 ** (2 * Q) // (lo * lo * hi * hi * D2))
    nl = (n0 * lo * hi - 2 ** Q * d) // (lo * hi) - 1; nh = (n0 * lo * hi + 2 ** Q * d) // (lo * hi) + 2
    sl = isqrt((nl * nl * 100000 + 64 * 2 ** (2 * Q)) // (64 * 100000)); sh = isqrt((nh * nh * 100000 + 64 * 2 ** (2 * Q)) // (64 * 100000)) + 1
    ys = []
    for c in range(64):
        y, wv = dot(X0, MT[c]), dot(x1, MT[c])
        Lh = hi * 2 ** sN * y + 2 ** (Q + SS) * wv; Ll = lo * 2 ** sN * y + 2 ** (Q + SS) * wv
        cs = [Fraction(L * 2 ** (Q + SBy), h * DLy * s) for L, h in ((Lh, hi), (Ll, lo)) for s in (sl, sh)]
        m = round((max(cs) + min(cs)) / 2); ys.append(m)
        RYmax = max(RYmax, ceil(max(abs(m - x) for x in cs)))
    Yc[(a, b, j)] = ys; rdat[(a, b, j)] = (nl, nh, sl, sh, wb)
RY = RYmax + 1
print("y pass: SBy", SBy, "RY", RY)
# pass 2: Zhat = 4032 y - 8 S_b - 63 S_i + S_all (scale 2^-SBy / 4032)
Sb = {b: [sum(Yc[(a, b, i)][c] for a in range(8) for i in range(T)) for c in range(64)] for b in range(8)}
Si = {i: [sum(Yc[(a, b, i)][c] for a in range(8) for b in range(8)) for c in range(64)] for i in range(T)}
Sa = [sum(Sb[b][c] for b in range(8)) for c in range(64)]
ER = 32 * (RY * 2 ** 75 + 2 ** SBy) * 2 ** (SBe + Q); DZ = 4032 ** 2 * 2 ** (2 * SBy)
e2 = []
for a, b, i in ratoms:
    Zh = [4032 * Yc[(a, b, i)][c] - 8 * Sb[b][c] - 63 * Si[i][c] + Sa[c] for c in range(64)]
    N = nsq(Zh); nzl = isqrt(N * 2 ** (2 * Q) // DZ); nzh = nzl + 1
    pE = ints(np.array([tE["p"][a, b, i]]), SBe)[0]
    assert nzl >= 0 and nzl ** 2 * DZ <= N * 2 ** (2 * Q) <= nzh ** 2 * DZ
    assert (pE - RE) * 2 ** (Q + SBy + 75) <= nzl * 2 ** (SBe + SBy + 75) - ER, ("nEt2 lo", a, b, i)
    assert nzh * 2 ** (SBe + SBy + 75) + ER <= (pE + RE) * 2 ** (Q + SBy + 75), ("nEt2 hi", a, b, i)
    e2.append([nzl, nzh, pE])
print("nEt2 pass 2 (Lean mirror, exact) ok")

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
EAPT, ETPM = int(os.environ.get("FC_EAPT", "8")), int(os.environ.get("FC_ETPM", "4"))
dE, dC = SS - sE, SS - sC
pS_ = lambda a, b, j: ints(np.array([tR["p"][a, b, j]]), SBs)[0]
pN_ = lambda a, b, j: ints(np.array([tN["p"][a, b, j]]), SBn)[0]
erec = [list(rdat[k]) + [pS_(*k), pN_(*k)] + Yc[k] for k in ratoms]
WBe, OFFe, pke = packer(erec); WB2, OFF2, pk2 = packer(e2)
Wn = f"FiveAxioms.FC.W.S{SEED}_"
ef = [f"import FiveAxioms.FC.T{SEED}.NX_D\nimport FiveAxioms.FC.EChk\nimport FiveAxioms.FC.W{SEED}\n\n"
      f"/-! FC6 nEt2 frames, seed {SEED} (generated by analysis/fc6_etab.py; do not edit). -/\n", HDR,
      f"namespace {ns}\nopen FiveAxioms.FC.Tab\n",
      f"/-- `M~` columns: column `c` of `M = diag(g2) Wq2 / 8 (I − V Vᵀ) Wk2ᵀ diag(g2)` rounded to 2^-{SMT}. -/\nnoncomputable def MT : List (List ℤ) := {LL(MT)}",
      f"def E_RY : ℤ := {RY}\ndef E_RE : ℤ := {RE}\ndef E_WB : ℕ := {WBe}\ndef E_OFF : ℤ := {OFFe}\ndef E2_WB : ℕ := {WB2}\ndef E2_OFF : ℤ := {OFF2}",
      f"/-- `S_b = Σ_(a,i) y(a, b, i)`, `S_i = Σ_(a,b) y(a, b, i)`, `S_all` (scale 2^-{SBy}). -/\nnoncomputable def Sb : List (List ℤ) := {LL([Sb[b] for b in range(8)])}",
      f"noncomputable def Sab : List (List ℤ) := {LL([[sum(Yc[(a, b, i)][c] for i in range(T)) for c in range(64)] for a in range(8) for b in range(8)])}",
      f"noncomputable def Si : List (List ℤ) := {LL([Si[i] for i in range(T)])}",
      f"noncomputable def Sa : List ℤ := {L([f'({v})' for v in Sa])}",
      f"end {ns}\n"]
wtx(OUT / "EFrames.lean", "\n".join(ef))
wtx(OUT / "E_D.lean", f"import FiveAxioms.FC.T{SEED}.EFrames\n\n/-! FC6 nEt2 pass-1 records, seed {SEED} (generated). -/\n\n{HDR}\nnamespace {ns}\n"
    f"/-- packed (nl, nh, sl, sh, wb, sR, nPR, y_0..63) per atom n = 504 a + 63 b + i. -/\nnoncomputable def EP : List ℕ := {L([pke(r) for r in erec])}\n"
    f"/-- packed (nzl, nzh, nEt2) per atom. -/\nnoncomputable def E2P : List ℕ := {L([pk2(r) for r in e2])}\nend {ns}\n")
mods = ["EFrames", "E_D"]
for ci in range(8):
    md = f"EM_{ci}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.EFrames\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    for c in range(8 * ci, 8 * ci + 8):
        lines.append(f"theorem ok{c} : chkMTc {Wn}g2 {Wn}Wq2 {Wn}Wk2 {Wn}Vp {SPV} {SM} {SMT} MT {c} = true := by\n  decide +kernel")
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
md = "ES_0"; mods.append(md)
lines = [f"import FiveAxioms.FC.T{SEED}.E_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
lines += [f"theorem b{b} : chkSb Sab Sb {b} = true := by\n  decide +kernel" for b in range(8)]
lines.append("theorem sa : chkSa Sb Sa = true := by\n  decide +kernel")
lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
for a in range(8):
    md = f"ESab_{a}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.E_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    lines += [f"theorem ab{b} : chkSab E_WB E_OFF EP Sab {a} {b} = true := by\n  decide +kernel" for b in range(8)]
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
for ci, i0 in enumerate(range(0, T, 8)):
    md = f"ES_{ci + 1}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.E_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    lines += [f"theorem i{i} : chkSi E_WB E_OFF EP Si {i} = true := by\n  decide +kernel" for i in range(i0, min(i0 + 8, T))]
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
for ci, a0 in enumerate(range(0, len(ratoms), EAPT * ETPM)):
    md = f"E_{ci}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.E_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    for b0 in range(a0, min(a0 + EAPT * ETPM, len(ratoms)), EAPT):
        k = b0 // EAPT
        lines.append(f"theorem ok{k} : chkEAtoms {Q} {SX} {sN} {SS} {SMT} {SBs} {SBn} {SBy} {dE} {dC} R_RS R_RN E_RY MT CC e0 SIG NX NX_WB NX_OFF "
                     f"E_WB E_OFF ((AR.drop {k * EAPT}).take {EAPT}) ((EP.drop {k * EAPT}).take {EAPT}) = true := by\n  decide +kernel")
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
E2APT = 32
for ci, a0 in enumerate(range(0, len(ratoms), E2APT * 4)):
    md = f"EZ_{ci}"; mods.append(md)
    lines = [f"import FiveAxioms.FC.T{SEED}.E_D\n", HDR, f"namespace {ns}.{md}\nopen FiveAxioms.FC.Tab {ns}\n"]
    for b0 in range(a0, min(a0 + E2APT * 4, len(ratoms)), E2APT):
        k = b0 // E2APT
        lines.append(f"theorem ok{k} : chkE2Atoms {Q} {SBy} {SBe} E_RE E_RY Sb Si Sa E_WB E_OFF EP E2_WB E2_OFF "
                     f"((AR.drop {k * E2APT}).take {E2APT}) ((E2P.drop {k * E2APT}).take {E2APT}) = true := by\n  decide +kernel")
    lines.append(f"end {ns}.{md}\n"); wtx(OUT / f"{md}.lean", "\n".join(lines))
wtx(OUT / "emodules.txt", "\n".join(mods) + "\n")
import json
(RT / f"results/explain/fc6-etab-s{SEED}.json").write_text(json.dumps(dict(seed=SEED, SM=SM, SMT=SMT, SBy=SBy, RY=RY, SBe=SBe, RE=RE,
    frozen_r=float(tE["r"]), modules=len(mods), EAPT=EAPT, ETPM=ETPM), indent=1))
print("seed", SEED, "E modules", len(mods))

# ---- semantic summary module ETab
def refs(prefix_fn, n): return ", ".join(prefix_fn(k) for k in range(n))
er = [f"E_{a0 // (EAPT * ETPM)}.ok{a0 // EAPT}" for a0 in range(0, len(ratoms), EAPT)]
zr = [f"EZ_{a0 // (E2APT * 4)}.ok{a0 // E2APT}" for a0 in range(0, len(ratoms), E2APT)]
WS = f"W.θ{SEED}.toL2W"; VS = f"W.V{SEED}"
tl = [f"import FiveAxioms.FC.ESem\nimport FiveAxioms.FC.T{SEED}.RTab\nimport FiveAxioms.FC.T{SEED}.E_D\n" +
      "\n".join(f"import FiveAxioms.FC.T{SEED}.{m}" for m in mods if m not in ("EFrames", "E_D")) + "\n",
      f"/-! FC6 nEt2 table, seed {SEED}: for every (a, b, i), |nEt2 − ‖g2 ⊙ Wk2 (Q2 − q_tok − q_pos − Er)‖| is within the frozen radius\n"
      f"(Er with the stored projection V{SEED}). -/\n", HDR, f"namespace {ns}\nopen FiveAxioms FiveAxioms.X FiveAxioms.FC.Tab\n",
      "theorem MT_len : MT.length = 64 := by decide +kernel",
      "theorem MT_col : ∀ k : Fin 64, (MT.getD k.val []).length = 64 := by decide +kernel",
      f"theorem G2_len : {Wn}g2.length = 64 := by decide +kernel",
      f"theorem WQ_len : {Wn}Wq2.length = 64 := by decide +kernel",
      f"theorem WQ_row : ∀ e : Fin 64, ({Wn}Wq2.getD e.val []).length = 64 := by decide +kernel",
      f"theorem WK_row : ∀ e : Fin 64, ({Wn}Wk2.getD e.val []).length = 64 := by decide +kernel",
      f"theorem VP_len : {Wn}Vp.length = 64 := by decide +kernel",
      f"theorem VP_row : ∀ e : Fin 64, ({Wn}Vp.getD e.val []).length = 16 := by decide +kernel",
      f"theorem MT_ok (k : ℕ) (hk : k < 64) : chkMTc {Wn}g2 {Wn}Wq2 {Wn}Wk2 {Wn}Vp {SPV} {SM} 80 MT k = true := by\n"
      f"  interval_cases k\n  exacts [{refs(lambda c: f'EM_{c // 8}.ok{c}', 64)}]",
      f"""/-- the stored `M~` columns are within 2^-81 of `Mr` (θ, V{SEED}). -/
theorem MT_close (c e : Fin 64) : |lR (MT.getD c.val []) 80 e - Mr {WS} {VS} e c| ≤ 1 / 2 ^ 81 := by
  rw [← mtCol_real {WS} {VS} {Wn}g2 {Wn}Wq2 {Wn}Wk2 {Wn}Vp {sg2} {sWq} {sWk} {sVp} {SPV} {SM} G2_len WQ_len WQ_row WK_row VP_len VP_row
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num) (by norm_num) c e]
  exact mt_close _ _ _ _ _ {SPV} {SM} c (MT_ok c.val c.isLt) e""",
      f"""theorem E_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < EP.length, (match ((AR[n]'hn), EP[n]) with
      | (abj, p) => chkSig {SX} {Q} (cent64 (e0 abj.1 (abj.2.2 - 1))) (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 &&
        chkRCore {Q} {sN} {SS} {SMT} {SBs} {SBn} {SBy} R_RS R_RN E_RY MT (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).1
          (SIG.getD (abj.1 * 63 + (abj.2.2 - 1)) (0, 0)).2 (mkX0 {dE} {dC} CC (e0 abj.2.1 abj.2.2))
          (unpk NX_WB NX_OFF 64 (NX.getD (abj.1 * 63 + (abj.2.2 - 1)) 0))
          ((unpk E_WB E_OFF 71 p).getD 0 0) ((unpk E_WB E_OFF 71 p).getD 1 0) ((unpk E_WB E_OFF 71 p).getD 2 0)
          ((unpk E_WB E_OFF 71 p).getD 3 0) ((unpk E_WB E_OFF 71 p).getD 4 0) ((unpk E_WB E_OFF 71 p).getD 5 0)
          ((unpk E_WB E_OFF 71 p).getD 6 0) ((unpk E_WB E_OFF 71 p).drop 7)) = true :=
  zipAll_chunk _ AR EP {EAPT} {len(er)} (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [{', '.join(er)}]) n hn""",
      f"""theorem EZ_rows (n : ℕ) (hn : n < AR.length) :
    ∃ hP : n < E2P.length, (match ((AR[n]'hn), E2P[n]) with
      | (abi, p) => chkE2 {Q} {SBy} {SBe} E_RE E_RY Sb Si Sa (yE E_WB E_OFF EP (504 * abi.1 + 63 * abi.2.1 + abi.2.2)) abi.2.1 abi.2.2
          ((unpk E2_WB E2_OFF 3 p).getD 0 0) ((unpk E2_WB E2_OFF 3 p).getD 1 0) ((unpk E2_WB E2_OFF 3 p).getD 2 0)) = true :=
  zipAll_chunk _ AR E2P {E2APT} {len(zr)} (by simp [AR]) (by
    intro c hc
    interval_cases c
    exacts [{', '.join(zr)}]) n hn""",
      f"""theorem AR_get (a b : Fin 8) (i : Fin 63) (hn : 504 * a.val + 63 * b.val + i.val < AR.length) :
    (AR[504 * a.val + 63 * b.val + i.val]'hn) = (a.val, b.val, i.val) := by
  simp only [AR, List.getElem_map, List.getElem_range]
  rw [show (504 * a.val + 63 * b.val + i.val) / 504 = a.val by omega, show (504 * a.val + 63 * b.val + i.val) / 63 % 8 = b.val by omega,
    show (504 * a.val + 63 * b.val + i.val) % 63 = i.val by omega]""",
      f"""/-- the certified `y = ln0(R1) · M~` records, against `Mr`. -/
theorem E_y (a b : Fin 8) (i : Fin 63) (c : Fin 64) :
    |((yE E_WB E_OFF EP (504 * a.val + 63 * b.val + i.val)).getD c.val 0 : ℝ) / 2 ^ {SBy} - mcol {WS} {VS} a b i c| ≤
      (E_RY : ℝ) / 2 ^ {SBy} + 1 / 2 ^ 75 := by
  apply y_mcol {WS} {VS} MT c (MT_close c) a b i
  set n := 504 * a.val + 63 * b.val + i.val with hn_def
  have hn : n < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
  obtain ⟨hP, h⟩ := E_rows n hn
  rw [AR_get a b i hn] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hsig, hcore⟩ := h
  set i' : Fin 63 := ⟨i.val - 1, by omega⟩ with hi_def
  set m := a.val * 63 + (i.val - 1) with hm_def
  have hm : m < AT.length := by simp only [AT, List.length_map, List.length_range]; omega
  obtain ⟨hNP, hNX⟩ := NX_rows m hm
  have hAT : (AT[m]'hm) = (a.val, i.val - 1) := by
    simp only [AT, List.getElem_map, List.getElem_range]
    rw [show m / 63 = a.val by omega, show m % 63 = i.val - 1 by omega]
  rw [hAT] at hNX
  rw [getD_eq NX 0 m hNP] at hcore
  obtain ⟨-, -, t3⟩ := rrow_sound (e0 a.val (i.val - 1)) (e0 b.val i.val) G1 B1 CC _ WV1 WO1 WV1T WO1T MT
    {SX} {sg1} {sb1} {sWv} {sWo} {Q} {sN} {SS} {SMT} {SBs} {SBn} {SBy} {dE} {dC} R_RS R_RN E_RY _ _ _ _ _ _ _ _ _ _
    (e0_len a i') (e0_len b i) G1_len B1_len WV1_len WO1_len WV1T_eq WO1T_eq CC_ok
    (by rw [hNX]) (by norm_num) (by norm_num) (by norm_num) hsig hcore
    _ _ (e0_lR a i') (e0_lR b i) _ _ g_lR b_lR _ _ Wv_eq Wo_eq
  have hk : c.val < MT.length := by rw [MT_len]; exact c.isLt
  have hk' : c.val < ((unpk E_WB E_OFF 71 (EP[n]'hP)).drop 7).length := by simp only [List.length_drop, unpk_length]; omega
  have hlen : (MT[c.val]'hk).length = 64 := by rw [← getD_eq MT [] c.val hk]; exact MT_col c
  have t := t3 c.val hk hk' hlen
  have e1 : ∀ h, ((unpk E_WB E_OFF 71 (EP[n]'hP)).drop 7)[c.val]'h = (yE E_WB E_OFF EP n).getD c.val 0 := by
    intro h; rw [yE, getD_eq EP 0 n hP, getD_eq _ 0 c.val (by simp only [List.length_drop, unpk_length]; omega)]
  have e2 : ∀ e : Fin 64, lR (MT[c.val]'hk) {SMT} e = lR (MT.getD c.val []) {SMT} e := fun e => by rw [getD_eq MT [] c.val hk]
  rw [e1] at t; simp only [e2] at t; exact t""",
      f"""/-- **nEt2 certified** (frozen radius {float(tE['r']):.3e}): for every (a, b, i),
`|nEt2(a, b, i) − ‖g2 ⊙ Wk2 (Q2 − q_tok − q_pos − Er)(a, b, i)‖| ≤ E_RE / 2^{SBe}`, Er with V{SEED}. -/
theorem E_sound (a b : Fin 8) (i : Fin 63) :
    |((unpk E2_WB E2_OFF 3 (E2P.getD (504 * a.val + 63 * b.val + i.val) 0)).getD 2 0 : ℝ) / 2 ^ {SBe} - X.nrm (vEt {WS} {VS} a b i)| ≤
      (E_RE : ℝ) / 2 ^ {SBe} := by
  refine etab_generic {WS} {VS} EP E2P E_WB E2_WB E_OFF E2_OFF Sab Sb Si Sa {Q} {SBy} {SBe} E_RE E_RY E_y ?_ ?_ ?_ ES_0.sa ?_ a b i
  · intro a b
    have ha := a.isLt; have hb := b.isLt
    obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
    simp only at ha hb ⊢
    interval_cases a <;> interval_cases b
    exacts [{refs(lambda k: f'ESab_{k // 8}.ab{k % 8}', 64)}]
  · intro b
    have hb := b.isLt; obtain ⟨b, _⟩ := b; simp only at hb ⊢
    interval_cases b
    exacts [{refs(lambda k: f'ES_0.b{k}', 8)}]
  · intro i
    have hi := i.isLt; obtain ⟨i, _⟩ := i; simp only at hi ⊢
    interval_cases i
    exacts [{refs(lambda k: f'ES_{k // 8 + 1}.i{k}', 63)}]
  · intro a b i
    have hn : 504 * a.val + 63 * b.val + i.val < AR.length := by simp only [AR, List.length_map, List.length_range]; omega
    obtain ⟨hP, h⟩ := EZ_rows _ hn
    rw [AR_get a b i hn] at h
    rw [getD_eq E2P 0 _ hP]; exact h
"""]
tl.append(f"end {ns}\n")
wtx(OUT / "ETab.lean", "\n".join(tl))
print("ETab written")
