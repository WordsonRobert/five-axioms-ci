"""FC6: generate lean/FiveAxioms/FC/T<s>/EInst.lean, the E_s instance for seed s.

Every scale, table index and radius is read from the seed's own certified files (W<s>.lean, T<s>/{HTab,VTab,PTab,RTab,
ETab,GTab,Frames}.lean); nothing is fitted or tuned. The generated file defines the inputs D_s : EIn, proves
EHyp 64 θ_s V_s D_s from the certified tables, and states the instance theorems fc5_s<s> and fc5m_s<s>.

usage: python analysis/fc6_einst.py SEED
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "FiveAxioms"

COLS = [("al", "AL", 16), ("be", "BE", 16), ("pV", "PV", 16), ("qy", "QY", 16), ("Fq", "FQ", 16), ("Fr", "FR", 8)]


def one(pat: str, text: str, what: str) -> tuple[str, ...]:
    m = re.search(pat, text, re.S)
    if not m:
        raise SystemExit(f"fc6_einst: cannot read {what}")
    return m.groups()


def params(s: int) -> dict:
    T = LEAN / "FC" / f"T{s}"
    W = (LEAN / "FC" / f"W{s}.lean").read_text()
    H = (T / "HTab.lean").read_text()
    Vt = (T / "VTab.lean").read_text()
    Pt = (T / "PTab.lean").read_text()
    Rt = (T / "RTab.lean").read_text()
    Et = (T / "ETab.lean").read_text()
    Gt = (T / "GTab.lean").read_text()
    p: dict = {"s": s, "th": f"θ{s}", "V": f"V{s}", "S": f"S{s}_"}
    for fld, pat in [("g2", r"g2 := fun e => \(S\d_g2.*?/ 2 \^ (\d+)"), ("b2", r"b2 := fun e => \(S\d_b2.*?/ 2 \^ (\d+)"),
                     ("Wv2", r"Wv2 := fun a f => .*?/ 2 \^ (\d+)"), ("Wo2", r"Wo2 := fun a f => .*?/ 2 \^ (\d+)"),
                     ("gf", r"gf := fun e => .*?/ 2 \^ (\d+)"), ("U", r"U := fun e y => .*?/ 2 \^ (\d+)")]:
        p[fld] = int(one(pat, W, f"θ scale {fld}")[0])
    p["cols"] = {}
    for nm, L, np_ in COLS:
        hb, hL, hsc, hden = one(rf"tabR H_{nm}_WB H_{nm}_OFF {np_} HP_{nm} (\d+) .*?colR (\w+) (\d+) k\.val e\| ≤\s*"
                                rf"\(H_{nm}_RADN : ℝ\) / (.*?) := by", H, f"H_{nm}")
        vb, vL, vsc, vden = one(rf"tabR V_{nm}_WB V_{nm}_OFF {np_} VP_{nm} (\d+) .*?colR (\w+) (\d+) k\.val e\| ≤\s*"
                                rf"\(V_{nm}_RADN : ℝ\) / (.*?) := by", Vt, f"V_{nm}")
        assert hL == vL == L and hsc == vsc, (nm, hL, vL, hsc, vsc)
        p["cols"][nm] = dict(L=L, np=np_, sc=int(hsc), hb=int(hb), hden=hden.strip(), vb=int(vb), vden=vden.strip())
    p["psb"], p["uq"] = map(int, one(r"pvv \(x\.val \* 63 \+ j\.val\) \(4 \+ k\.val\) (\d+) - .*?colR UQ (\d+)", Pt, "P psi"))
    p["vsb"], p["c1"] = map(int, one(r"pvv \(x\.val \* 63 \+ j\.val\) 3 (\d+) - X\.nrm .*?lR C1 (\d+) e", Pt, "P nv1"))
    p["rn"] = int(one(r"\) 6 (\d+) - X\.nrm \(cent \(R1θ", Rt, "R nPR")[0])
    p["rs"] = int(one(r"\) 5 (\d+) - sig lnEps \(R1θ", Rt, "R sR")[0])
    p["ra"], p["ral"] = map(int, one(r"\(7 \+ k\.val\) (\d+) -\s*∑ e : Fin 64, ln0 lnEps \(R1θ a b j\) e \* colR AL (\d+)", Rt, "R nRa"))
    p["es"] = int(one(r"getD 2 0 : ℝ\) / 2 \^ (\d+) - X\.nrm \(vEt", Et, "E")[0])
    p["alA"], p["sa"], p["beA"], p["cAe"] = map(int, one(
        r"toM 64 16 \(trL 64 AL\) (\d+) \* Matrix\.diagonal \(toV 16 SA (\d+)\) \*\s*\(toM 64 16 \(trL 64 BE\) (\d+)\)ᵀ\) k j \* v j\) ≤ "
        r"\(\(cA : ℝ\) / 2 \^ (\d+)\)", Gt, "gramA"))
    p["pvsv"], p["qvV"], p["cVe"] = map(int, one(
        r"colSc \(trL 64 PV\) SV\) (\d+) \* \(toM 64 16 \(trL 64 QV\) (\d+)\)ᵀ\) k j \* v j\) ≤\s*\(\(cV : ℝ\) / 2 \^ (\d+)\)", Gt, "gramV"))
    p["uq1"], p["q1"], p["c1e"] = map(int, one(
        r"toM 64 16 \(trL 64 UQ\) (\d+) \* \(toM 64 16 \(trL 64 Q1\) (\d+)\)ᵀ\) k j \* v j\) ≤\s*\(\(c1 : ℝ\) / 2 \^ (\d+)\)", Gt, "gram1"))
    p["qvQ"] = int(one(r"\(toM 16 64 QV (\d+)\)ᵀ k j", Gt, "gramQV")[0])
    p["q1Q"] = int(one(r"\(toM 16 64 Q1 (\d+)\)ᵀ k j", Gt, "gramQ1")[0])
    p["orN"], p["orE"] = one(r"def orthC : ℝ := \((\d+) : ℝ\) / 2 \^ (\d+)", Gt, "orthC")
    c = p["cols"]
    # consistency of the column scales across the certified files
    assert c["al"]["sc"] == p["alA"] == p["ral"], "AL scale"
    assert c["be"]["sc"] == p["beA"], "BE scale"
    assert p["qvV"] == p["qvQ"] and c["qy"]["sc"] == p["qvV"] + 6, "QV/QY scale"
    assert p["uq"] == p["uq1"] and p["q1"] == p["q1Q"], "UQ/Q1 scale"
    p["sv"] = p["pvsv"] - c["pV"]["sc"]
    p["rq"] = p["gf"] + p["U"] + 3 + 6
    assert c["Fq"]["sc"] == p["g2"] + p["Wv2"] + p["Wo2"] + c["qy"]["sc"], "FQ scale"
    assert c["Fr"]["sc"] == p["g2"] + p["Wv2"] + p["Wo2"] + p["rq"], "FR scale"
    return p


def gen(p: dict) -> str:
    s, th, V, S = p["s"], p["th"], p["V"], p["S"]
    c = p["cols"]
    qv, qy, rq = p["qvV"], c["qy"]["sc"], p["rq"]
    fq = "\n".join(f"  | ⟨{k}, _⟩ => exact FQ_ok_{k}" for k in range(16))
    fr = "\n".join(f"  | ⟨{k}, _⟩ => exact FR_ok_{k}" for k in range(8))
    tabs = []
    for nm, L, np_ in COLS:
        d = c[nm]
        tabs.append(f"  h{nm} := fun x j r => ivR 64 (tQ H_{nm}_WB H_{nm}_OFF {np_} HP_{nm} {d['hb']} (x.val * 63 + j.val) r.val) "
                    f"(H_{nm}_RADN / {d['hden']})")
        tabs.append(f"  v{nm} := fun x j r => ivR 64 (tQ V_{nm}_WB V_{nm}_OFF {np_} VP_{nm} {d['vb']} (x.val * 63 + j.val) r.val) "
                    f"(V_{nm}_RADN / {d['vden']})")
    cts = []
    for nm, L, np_ in COLS:
        cts.append(f"""theorem ct_{nm} : ColTabs 64 W.{th} D{s}.{nm} D{s}.h{nm} D{s}.v{nm} :=
  coltabs_of (P := 64) W.{th} (qcol (m := {np_}) {L} {c[nm]['sc']}) _ _ _ _
    (fun x j r => by rw [cdot_qcol, tQ_eq]; have := H_{nm}_sound x j r; push_cast at this ⊢; exact this)
    (fun x j r => by rw [cdot_qcol, tQ_eq]; have := V_{nm}_sound x j r; push_cast at this ⊢; exact this)
""")
    cts_s = "\n".join(cts)
    return f"""import FiveAxioms.FC.EInst
import FiveAxioms.FC.T{s}.HTab
import FiveAxioms.FC.T{s}.VTab
import FiveAxioms.FC.T{s}.RTab
import FiveAxioms.FC.T{s}.PTab
import FiveAxioms.FC.T{s}.ETab
import FiveAxioms.FC.T{s}.GTab

/-! FC6: the E_s instance for seed {s} (generated by analysis/fc6_einst.py; do not edit).

`D{s}` holds the inputs of the frozen evaluator `Es`: stored columns and frames, Gram constants, and the certified H/V/P/R/E
tables as intervals (centre ± certified radius, rounded outward to scale 2^-64). `hyp{s}` proves `EHyp 64 θ_{s} V_{s} D{s}`
from the certified table theorems; `fc5_s{s}` and `fc5m_s{s}` are the registered instance statements (FC-A4). -/

set_option maxRecDepth 100000

namespace FiveAxioms.FC.T{s}

open Finset Matrix FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC FiveAxioms.FC.Ev

theorem shAL : shp 16 64 AL := ⟨AL_len, AL_col⟩
theorem shBE : shp 16 64 BE := ⟨BE_len, BE_col⟩
theorem shPV : shp 16 64 PV := ⟨PV_len, PV_col⟩
theorem shUQ : shp 16 64 UQ := ⟨UQ_len, UQ_col⟩
theorem QV_len : QV.length = 16 := by have := QY_len; simpa [QY] using this
theorem QV_col (k : Fin 16) : (QV.getD k.val []).length = 64 := by
  have := QY_col k; simp only [QY] at this; rwa [gD_map _ _ _ [] _ (by rw [QV_len]; exact k.isLt), cent64_length] at this
theorem shQV : shp 16 64 QV := ⟨QV_len, QV_col⟩
theorem shQ1 : shp 16 64 Q1 := ⟨by decide, by decide⟩
theorem SV_len : SV.length = 16 := by decide

/-- cent of a stored `qV` column. -/
theorem cent_qV (r : Fin 16) (e : Fin 64) :
    cent (fun g => (qcol (m := 16) QV {qv} g r : ℝ)) e = (qcol (m := 16) QY {qy} e r : ℝ) := by
  have h := cent64_lR (QV.getD r.val []) (QV_col r) {qv} e
  have e1 : (fun g => (qcol (m := 16) QV {qv} g r : ℝ)) = lR (QV.getD r.val []) {qv} := by
    funext g; simp only [qcol, lR]; push_cast; rfl
  rw [e1, ← h]
  simp only [qcol, lR, QY]; rw [gD_map _ _ _ [] _ (by rw [QV_len]; exact r.isLt)]; push_cast; rfl

theorem FQ_ok (r : Fin 16) : FQ.getD r.val [] = hadL W.{S}g2 (matvecL W.{S}Wv2 (matvecL W.{S}Wo2 (QY.getD r.val []))) := by
  match r with
{fq}
  | ⟨n + 16, h⟩ => exact absurd h (by omega)

theorem FR_ok (t : Fin 8) : FR.getD t.val [] = hadL W.{S}g2 (matvecL W.{S}Wv2 (matvecL W.{S}Wo2 (RQ.getD t.val []))) := by
  match t with
{fr}
  | ⟨n + 8, h⟩ => exact absurd h (by omega)

theorem t_g2 (e : Fin 64) : W.{th}.g2 e = (W.{S}g2.getD e.val 0 : ℚ) / 2 ^ {p['g2']} := rfl
theorem t_Wv2 (a f : Fin 64) : W.{th}.Wv2 a f = ((W.{S}Wv2.getD a.val []).getD f.val 0 : ℚ) / 2 ^ {p['Wv2']} := rfl
theorem t_Wo2 (a f : Fin 64) : W.{th}.Wo2 a f = ((W.{S}Wo2.getD a.val []).getD f.val 0 : ℚ) / 2 ^ {p['Wo2']} := rfl
theorem t_gf (e : Fin 64) : W.{th}.gf e = (W.{S}gf.getD e.val 0 : ℚ) / 2 ^ {p['gf']} := rfl
theorem t_U (e : Fin 64) (y : Fin 8) : W.{th}.U e y = ((W.{S}U.getD e.val []).getD y.val 0 : ℚ) / 2 ^ {p['U']} := rfl

theorem g2_len : W.{S}g2.length = 64 := by decide
theorem gf_len : W.{S}gf.length = 64 := by decide
theorem U_len : W.{S}U.length = 64 := by decide
theorem U_row : ∀ e : Fin 64, (W.{S}U.getD e.val []).length = 8 := by decide
theorem Wv2_len : W.{S}Wv2.length = 64 := by decide
theorem Wv2_row : ∀ e : Fin 64, (W.{S}Wv2.getD e.val []).length = 64 := by decide
theorem Wo2_len : W.{S}Wo2.length = 64 := by decide
theorem Wo2_row : ∀ e : Fin 64, (W.{S}Wo2.getD e.val []).length = 64 := by decide

/-- the frame list identity, read as rationals: `g2 ⊙ Wv2 Wo2 c`. -/
theorem frame_lR (c : List ℤ) (hc : c.length = 64) (sc : ℕ) (e : Fin 64) :
    lR (hadL W.{S}g2 (matvecL W.{S}Wv2 (matvecL W.{S}Wo2 c))) ({p['g2']} + ({p['Wv2']} + ({p['Wo2']} + sc))) e =
      ((W.{th}.g2 e * ∑ f, W.{th}.Wv2 e f * ∑ g, W.{th}.Wo2 f g * ((c.getD g.val 0 : ℚ) / 2 ^ sc) : ℚ) : ℝ) := by
  have h1 : (matvecL W.{S}Wo2 c).length = 64 := by rw [matvecL_length, Wo2_len]
  have h2 : (matvecL W.{S}Wv2 (matvecL W.{S}Wo2 c)).length = 64 := by rw [matvecL_length, Wv2_len]
  rw [hadL_lR _ _ g2_len h2, matvec_lR _ _ Wv2_len Wv2_row h1]
  simp only [matvec_lR _ _ Wo2_len Wo2_row hc]
  simp only [lR, mQ, t_g2, t_Wv2, t_Wo2]; push_cast; rfl

theorem ucol_len (t : ℕ) : (ucol W.{S}U t).length = 64 := by simp [ucol, U_len]

/-- `cent r_t` is the stored readout column `RQ_t`. -/
theorem cent_rT (t : Fin 8) (e : Fin 64) : cent (rT W.{th} t) e = (qcol (m := 8) RQ {rq} e t : ℝ) := by
  have hrow : (hadL W.{S}gf (ucol W.{S}U t.val)).length = 64 := hadL_length _ _ gf_len (ucol_len _)
  have hR : RQ.getD t.val [] = cent64 (hadL W.{S}gf (ucol W.{S}U t.val)) := by
    simp only [RQ]; exact gD_range _ _ _ _ t.isLt
  have e1 : rT W.{th} t = lR (hadL W.{S}gf (ucol W.{S}U t.val)) ({p['gf']} + {p['U'] + 3}) := by
    funext g
    rw [hadL_lR _ _ gf_len (ucol_len _)]
    simp only [rT, lR, ucol, t_gf, t_U]
    rw [gD_map _ _ _ [] _ (by rw [U_len]; exact g.isLt), lsum_fin _ (U_row g)]
    have : ∀ z : Fin 8, (W.{S}U.getD g.val [])[z.val]'(by rw [U_row g]; exact z.isLt) = (W.{S}U.getD g.val []).getD z.val 0 :=
      fun z => (getD_eq _ 0 z.val _).symm
    simp only [this]; push_cast; rw [← Finset.sum_div]; field_simp; ring
  rw [e1, ← cent64_lR _ hrow ({p['gf']} + {p['U'] + 3}) e]
  simp only [qcol, lR, hR]; push_cast; norm_num

theorem RQ_col (t : Fin 8) : (RQ.getD t.val []).length = 64 := by
  simp only [RQ]; rw [gD_range _ _ _ _ t.isLt, cent64_length]; exact hadL_length _ _ gf_len (ucol_len _)

/-- **the E_s inputs for seed {s}.** -/
noncomputable def D{s} : EIn where
  al := qcol AL {c['al']['sc']}
  be := qcol BE {c['be']['sc']}
  sA := fun r => (SA.getD r.val 0 : ℚ) / 2 ^ {p['sa']}
  pV := qcol PV {c['pV']['sc']}
  sV := fun r => (SV.getD r.val 0 : ℚ) / 2 ^ {p['sv']}
  qV := qcol QV {qv}
  qy := qcol QY {qy}
  Fq := qcol FQ {c['Fq']['sc']}
  cq := fun r => ∑ e, W.{th}.b2 e * ∑ f, W.{th}.Wv2 e f * ∑ g, W.{th}.Wo2 f g * qcol (m := 16) QY {qy} g r
  Fr := qcol FR {c['Fr']['sc']}
  cr := fun t => ∑ e, W.{th}.b2 e * ∑ f, W.{th}.Wv2 e f * ∑ g, W.{th}.Wo2 f g * qcol (m := 8) RQ {rq} g t
  UQ := qcol UQ {p['uq']}
  q1 := qcol Q1 {p['q1']}
  c1 := fun e => (C1.getD e.val 0 : ℚ) / 2 ^ {p['c1']}
  cA := (cA : ℚ) / 2 ^ {p['cAe']}
  cQ1 := {p['orN']} / 2 ^ {p['orE']}
  c117 := (c1 : ℚ) / 2 ^ {p['c1e']}
  cQV := {p['orN']} / 2 ^ {p['orE']}
  cV := (cV : ℚ) / 2 ^ {p['cVe']}
{chr(10).join(tabs)}
  psi := fun x k r => ivR 64 (tQ P_WB P_OFF 20 PP {p['psb']} (x.val * 63 + k.val) (4 + r.val)) (P_RP / 2 ^ {p['psb']})
  nv1 := fun x k => upR 64 (tQ P_WB P_OFF 20 PP {p['vsb']} (x.val * 63 + k.val) 3) (P_RV / 2 ^ {p['vsb']})
  nRa := fun a b i r => ivR 64 (tQ R_WB R_OFF 23 RP {p['ra']} (a.val * 504 + b.val * 63 + i.val) (7 + r.val)) (R_RA / 2 ^ {p['ra']})
  nPR := fun a b i => upR 64 (tQ R_WB R_OFF 23 RP {p['rn']} (a.val * 504 + b.val * 63 + i.val) 6) (R_RN / 2 ^ {p['rn']})
  sR := fun a b i => ivR 64 (tQ R_WB R_OFF 23 RP {p['rs']} (a.val * 504 + b.val * 63 + i.val) 5) (R_RS / 2 ^ {p['rs']})
  nEt := fun a b i => upR 64 (tQ E2_WB E2_OFF 3 E2P {p['es']} (504 * a.val + 63 * b.val + i.val) 2) (E_RE / 2 ^ {p['es']})

{cts_s}
theorem f_qy (e : Fin 64) (r : Fin 16) : (D{s}.qy e r : ℝ) = cent (fun e => (D{s}.qV e r : ℝ)) e := (cent_qV r e).symm

theorem f_Fq (e : Fin 64) (r : Fin 16) : (D{s}.Fq e r : ℝ) = frv W.{th} (fun e => (D{s}.qV e r : ℝ)) e := by
  show (D{s}.Fq e r : ℝ) = frv W.{th} (fun g => (qcol (m := 16) QV {qv} g r : ℝ)) e
  rw [frv_eq _ _ (fun g => qcol (m := 16) QY {qy} g r) (fun g => cent_qV r g)]
  have h := frame_lR (QY.getD r.val []) (QY_col r) {qy} e
  rw [← FQ_ok r] at h
  have e1 : (D{s}.Fq e r : ℝ) = lR (FQ.getD r.val []) ({p['g2']} + ({p['Wv2']} + ({p['Wo2']} + {qy}))) e := by
    simp only [D{s}, qcol, lR]; push_cast; norm_num
  rw [e1, h]; rfl

theorem f_cq (r : Fin 16) : (D{s}.cq r : ℝ) = crv W.{th} (fun e => (D{s}.qV e r : ℝ)) := by
  show (D{s}.cq r : ℝ) = crv W.{th} (fun g => (qcol (m := 16) QV {qv} g r : ℝ))
  rw [crv_eq _ _ (fun g => qcol (m := 16) QY {qy} g r) (fun g => cent_qV r g)]; rfl

theorem f_Fr (e : Fin 64) (t : Fin 8) : (D{s}.Fr e t : ℝ) = frv W.{th} (rT W.{th} t) e := by
  rw [frv_eq _ _ (fun g => qcol (m := 8) RQ {rq} g t) (fun g => cent_rT t g)]
  have h := frame_lR (RQ.getD t.val []) (RQ_col t) {rq} e
  rw [← FR_ok t] at h
  have e1 : (D{s}.Fr e t : ℝ) = lR (FR.getD t.val []) ({p['g2']} + ({p['Wv2']} + ({p['Wo2']} + {rq}))) e := by
    simp only [D{s}, qcol, lR]; push_cast; norm_num
  rw [e1, h]; rfl

theorem f_cr (t : Fin 8) : (D{s}.cr t : ℝ) = crv W.{th} (rT W.{th} t) := by
  rw [crv_eq _ _ (fun g => qcol (m := 8) RQ {rq} g t) (fun g => cent_rT t g)]; rfl

theorem t_psi (x : Fin 8) (k : Fin 63) (r : Fin 16) :
    Iv.mem 64 ((ln0 lnEps (W.{th}.toL2W.e0 x k) ᵥ* rMat D{s}.UQ) r) (D{s}.psi x k r) := by
  refine mem_ivR ?_
  have h := (P_sound x k).1 r
  have e1 : (ln0 lnEps (W.{th}.toL2W.e0 x k) ᵥ* rMat D{s}.UQ) r =
      ∑ e : Fin 64, ln0 lnEps (W.{th}.toL2W.e0 x k) e * colR UQ {p['uq']} r.val e := by
    simp only [Matrix.vecMul, dotProduct, rMat, D{s}, qcol, colR]; push_cast; rfl
  rw [e1, tQ_eq]; push_cast; exact h

theorem t_nv1 (x : Fin 8) (k : Fin 63) :
    X.nrm (fun e => cent (W.{th}.toL2W.v1 x k) e - (D{s}.c1 e : ℝ)) ≤ (D{s}.nv1 x k : ℝ) / 2 ^ 64 := by
  refine le_upR' ?_
  have h := (P_sound x k).2
  have e1 : (fun e => cent (W.{th}.toL2W.v1 x k) e - (D{s}.c1 e : ℝ)) = fun e => cent (W.{th}.toL2W.v1 x k) e - lR C1 {p['c1']} e := by
    funext e; simp only [D{s}, lR]; push_cast; rfl
  rw [e1, tQ_eq]; push_cast; exact h

theorem t_nRa (a b : Fin 8) (i : Fin 63) (r : Fin 16) :
    Iv.mem 64 (cdot (ln0 lnEps (W.{th}.toL2W.R1 a b i)) D{s}.al r) (D{s}.nRa a b i r) := by
  refine mem_ivR ?_
  have h := (R_sound a b i).2.2 r
  rw [show D{s}.al = qcol AL {c['al']['sc']} from rfl, cdot_qcol, tQ_eq]; push_cast; exact h

theorem t_nPR (a b : Fin 8) (i : Fin 63) : X.nrm (cent (W.{th}.toL2W.R1 a b i)) ≤ (D{s}.nPR a b i : ℝ) / 2 ^ 64 := by
  refine le_upR' ?_
  have h := (R_sound a b i).1
  rw [tQ_eq]; push_cast; exact h

theorem t_sR (a b : Fin 8) (i : Fin 63) : Iv.mem 64 (sig lnEps (W.{th}.toL2W.R1 a b i)) (D{s}.sR a b i) := by
  refine mem_ivR ?_
  have h := (R_sound a b i).2.1
  rw [tQ_eq]; push_cast; exact h

theorem t_nEt (a b : Fin 8) (i : Fin 63) : X.nrm (vEt W.{th}.toL2W W.{V} a b i) ≤ (D{s}.nEt a b i : ℝ) / 2 ^ 64 := by
  refine le_upR' ?_
  have h := E_sound a b i
  rw [tQ_eq]; simp only [tabR]; push_cast; exact h

theorem c_nonneg : 0 ≤ D{s}.cA ∧ 0 ≤ D{s}.c117 ∧ 0 ≤ D{s}.cV := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [D{s}] <;> norm_num [cA, c1, cV]

theorem g_all : (∀ w : Fin 64 → ℝ, X.nrm (fun e => ∑ e', (A0m W.{th}.toL2W e e' - ∑ r, (D{s}.al e r : ℝ) * (D{s}.sA r : ℝ) * (D{s}.be e' r : ℝ)) * w e') ≤
      (D{s}.cA : ℝ) * X.nrm w) ∧
    (∀ w : Fin 16 → ℝ, X.nrm (rMat D{s}.q1 *ᵥ w) ≤ (D{s}.cQ1 : ℝ) * X.nrm w) ∧
    (∀ v : Fin 64 → ℝ, X.nrm ((M1m W.{th}.toL2W - rMat D{s}.UQ * (rMat D{s}.q1)ᵀ) *ᵥ v) ≤ (D{s}.c117 : ℝ) * X.nrm v) ∧
    (∀ w : Fin 16 → ℝ, X.nrm (rMat D{s}.qV *ᵥ w) ≤ (D{s}.cQV : ℝ) * X.nrm w) ∧
    (∀ v : Fin 64 → ℝ, X.nrm ((MVm W.{th} - PVm D{s} * (rMat D{s}.qV)ᵀ) *ᵥ v) ≤ (D{s}.cV : ℝ) * X.nrm v) := by
  have hO : (({p['orN']} / 2 ^ {p['orE']} : ℚ) : ℝ) = orthC := by simp only [orthC]; push_cast; ring
  have hO1 : (1 : ℝ) ≤ orthC := by norm_num [orthC]
  refine ⟨fun w => gA_of W.{th} D{s} _ _ ?_ gramA ?_ w, fun w => gmv_of _ _ _ _ ?_ gramQ1 ?_ w, fun v => gmv_of _ _ _ _ ?_ gram1 ?_ v,
    fun w => gmv_of _ _ _ _ ?_ gramQV ?_ w, fun v => gmv_of _ _ _ _ ?_ gramV ?_ v⟩
  · intro e e'; rw [Matrix.sub_apply, ABt_apply]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [toM, toV, trL_get shAL, trL_get shBE, D{s}, qcol]; push_cast; ring
  · exact le_of_eq (by simp only [D{s}]; push_cast; ring)
  · ext e r; simp only [rMat, D{s}, qcol, toM, Matrix.transpose_apply]; push_cast; rfl
  · show Real.sqrt orthC ≤ (({p['orN']} / 2 ^ {p['orE']} : ℚ) : ℝ); rw [hO]; exact sqrt_le_self' hO1
  · rw [show D{s}.UQ = qcol UQ {p['uq']} from rfl, show D{s}.q1 = qcol Q1 {p['q1']} from rfl, rMat_qcol shUQ, rMat_qcol shQ1]
  · exact le_of_eq (by simp only [D{s}]; push_cast; ring)
  · ext e r; simp only [rMat, D{s}, qcol, toM, Matrix.transpose_apply]; push_cast; rfl
  · show Real.sqrt orthC ≤ (({p['orN']} / 2 ^ {p['orE']} : ℚ) : ℝ); rw [hO]; exact sqrt_le_self' hO1
  · have hP : PVm D{s} = toM 64 16 (colSc (trL 64 PV) SV) {p['pvsv']} := by
      rw [show ({p['pvsv']} : ℕ) = {c['pV']['sc']} + {p['sv']} from rfl, toM_colSc SV_len (trL_shp shPV)]
      ext e r; rw [Matrix.mul_diagonal]; simp only [PVm, D{s}, qcol, toM, toV, trL_get shPV]; push_cast; rfl
    rw [hP, show D{s}.qV = qcol QV {qv} from rfl, rMat_qcol shQV]
  · exact le_of_eq (by simp only [D{s}]; push_cast; ring)

/-- **EHyp for seed {s}.** -/
theorem hyp{s} : EHyp 64 W.{th} W.{V} D{s} where
  gA := g_all.1
  gQ1 := g_all.2.1
  gX1 := g_all.2.2.1
  gQV := g_all.2.2.2.1
  gXV := g_all.2.2.2.2
  cA0 := c_nonneg.1
  c1170 := c_nonneg.2.1
  cV0 := c_nonneg.2.2
  fqy := f_qy
  fFq := f_Fq
  fcq := f_cq
  fFr := f_Fr
  fcr := f_cr
  tal := ct_al
  tbe := ct_be
  tpV := ct_pV
  tqy := ct_qy
  tFq := ct_Fq
  tFr := ct_Fr
  tpsi := t_psi
  tnv1 := t_nv1
  tnRa := t_nRa
  tnPR := t_nPR
  tsR := t_sR
  tnEt := t_nEt

/-- **E_{s}**: the frozen FC-DEF-E evaluator, instantiated for seed {s}. -/
noncomputable def E{s} : (Fin 63 → Fin 8) → Fin 63 → ℚ := Es 64 W.{th} W.{V} 8 D{s}

theorem sqrt64_eq : Real.sqrt ((64 : ℕ) : ℝ) = ((8 : ℚ) : ℝ) := by rw [sqrt64]; norm_num

/-- **FC-T5 instance, seed {s}.** -/
theorem fc5_s{s} (imax : ℕ) : FC5Stmt W.{th} W.{V} E{s} imax := Es_FC5 64 W.{th} W.{V} 8 D{s} sqrt64_eq hyp{s} imax

/-- **FC-T3a instance, seed {s}.** (`with_reducible`: the elaborator must not whnf the concrete `Real.lt` conclusion.) -/
theorem fc5m_s{s} (imax : ℕ) : FC5MarginStmt W.{th} W.{V} E{s} imax := by
  with_reducible exact margin_of_bound W.{th} W.{V} E{s} imax (fc5_s{s} imax)

end FiveAxioms.FC.T{s}
"""


def main() -> None:
    s = int(sys.argv[1])
    out = LEAN / "FC" / f"T{s}" / "EInst.lean"
    sys.path.insert(0, str(ROOT / "analysis"))
    from min_imports import min_text  # minimal imports (lake 4.37 log growth; DECISIONS FC6 imports)
    inst, edef = split_edef(gen(params(s)), s)
    (out.parent / "EDef.lean").write_text(min_text(edef))
    out.write_text(min_text(inst))
    print(f"wrote {out.relative_to(ROOT)} and EDef.lean")


# HA-008 option A (author decision 2026-12-25): the definitions of D_s and E_s live in FC/T<s>/EDef.lean, which imports only
# the generic evaluator (FC/EInst.lean) and the per-seed data modules (no certificate proofs). That file is the X-REG
# challenge-side closure; EInst.lean keeps every theorem (hyp_s, fc5_s, fc5m_s) and imports EDef.
EDEF_DATA = ["Frames", "GFrames", "PFrames", "RFrames", "VFrames", "EFrames", "NX_D", "P_D", "R_D", "E_D"] + \
    [f"{k}_{nm}_D" for k in "HV" for nm in ("al", "be", "pV", "qy", "Fq", "Fr")]


def split_edef(text: str, s: int) -> tuple[str, str]:
    lines = text.split("\n")
    def block(start: str) -> tuple[int, int]:
        a = next(i for i, l in enumerate(lines) if l.startswith(start))
        b = next(i for i in range(a + 1, len(lines)) if lines[i] == "")
        return a, b
    d0, d1 = block(f"/-- **the E_s inputs for seed {s}.** -/")
    e0, e1 = block(f"/-- **E_{s}**: the frozen FC-DEF-E evaluator")
    dtxt, etxt = "\n".join(lines[d0:d1]), "\n".join(lines[e0:e1])
    rest = lines[:d0] + lines[d1 + 1:e0] + lines[e1 + 1:]
    inst = "\n".join(rest).replace("import FiveAxioms.FC.EInst\n", f"import FiveAxioms.FC.EInst\nimport FiveAxioms.FC.T{s}.EDef\n", 1)
    opens = next(l for l in lines if l.startswith("open "))
    imps = "\n".join(["import FiveAxioms.FC.EInst"] + [f"import FiveAxioms.FC.T{s}.{m}" for m in EDEF_DATA])
    edef = f"""{imps}

/-! FC6: the definitions of the seed-{s} E_s inputs `D{s}` and of `E{s}` (generated by analysis/fc6_einst.py; do not edit).

X-REG challenge-side file (HA-008, option A): imports only the generic evaluator `FC/EInst.lean` and the seed-{s} data
modules, no certificate proofs. The instances `hyp{s}`, `fc5_s{s}`, `fc5m_s{s}` are proved in `FC/T{s}/EInst.lean`. -/

set_option maxRecDepth 100000

namespace FiveAxioms.FC.T{s}

{opens}

{dtxt}

{etxt}

end FiveAxioms.FC.T{s}
"""
    return inst, edef


if __name__ == "__main__":
    main()
