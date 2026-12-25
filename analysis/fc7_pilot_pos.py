"""FC7 pilot: staged kernel proof of `Epos` at given positions (seed 0, DIAGNOSTICS stream 8, doc 0).

Writes lean/.lake/FC7PilotPos.lean.  F, C, D enter as mirror literals (their own stage certificates are separate work);
each field of `mkPQ` is proved equal to its mirror literal by its own `decide +kernel`, then assembled by the
generic unfolding lemmas of FC/KPQ.lean.  Usage: python analysis/fc7_pilot_pos.py 3 28
"""
import sys
sys.path.insert(0, '.')
from fractions import Fraction
from pathlib import Path
import yaml
from fiveax.data import universe
from fiveax.fc import e_mirror as em

P = 64; SQD = Fraction(8); T = 63
cfg = yaml.safe_load(open("explain/checkpoints/a0-s0/config.yaml"))
u = universe.UniverseConfig(**cfg["universe"])
X = universe.corpus(u, 1, stream=8)[0][:, :T]
c = [int(t) for t in X[0]]
th, V0 = em.load_theta0(); D = em.load_D0(th); A = em.mkAtoms(P, th, V0, SQD)
F = em.fwd(P, th, A, SQD, c); C = em.mkCtx(P, D, F, c); rq = em.rq_of(th)
IS = [int(a) for a in sys.argv[1:]] or [5]
vals = {i: em.Epos(P, rq, D, F, C, c, i)[0] for i in IS}
w = 200; CB = 2 ** 90
pos = lambda x: max(x, 0); neg = lambda x: max(-x, 0)


def pack(ds):
    assert all(0 <= d <= CB for d in ds), max(ds)
    return sum(d << (w * k) for k, d in enumerate(ds))


def q(v):
    return (f"({pack([pos(I[0]) for I in v])}, {pack([neg(I[0]) for I in v])}, "
            f"{pack([pos(I[1]) for I in v])}, {pack([neg(I[1]) for I in v])})")


def L1(vs): return "[" + ", ".join(q(v) for v in vs) + "]"
def L2(vss): return "[" + ", ".join(L1(vs) for vs in vss) + "]"
def ilist(x):
    if isinstance(x, list): return "[" + ", ".join(ilist(y) for y in x) + "]"
    return f"({x})"


o = []
o.append(f"""import FiveAxioms.FC.KVec
import FiveAxioms.FC.KPQ
import FiveAxioms.FC.T0.EInst
open FiveAxioms FiveAxioms.X FiveAxioms.FC FiveAxioms.FC.Ev FiveAxioms.FC.Tab FiveAxioms.FC.Kr
set_option maxRecDepth 200000
namespace PilotE
abbrev KB : ℕ := 2 ^ {w}
abbrev Q4 := ℕ × ℕ × ℕ × ℕ
def iq (q : Q4) (k : ℕ) : Iv := ivP KB q.1 q.2.1 q.2.2.1 q.2.2.2 k
def g1 (L : List Q4) (a k : ℕ) : Iv := iq (L.getD a (0, 0, 0, 0)) k
def g2 (L : List (List Q4)) (a b k : ℕ) : Iv := iq ((L.getD a []).getD b (0, 0, 0, 0)) k
def cL : List ℕ := {c}
def cc (j : Fin 63) : Fin 8 := ⟨cL.getD j.val 0 % 8, Nat.mod_lt _ (by decide)⟩
def psiL : List (List Q4) := {L2(D.psi)}
def nv1L : List (List ℤ) := {ilist(D.nv1)}
def cqL : List ℤ := {[x.numerator for x in D.cq]}
def cqD : List ℕ := {[x.denominator for x in D.cq]}
def crL : List ℤ := {[x.numerator for x in D.cr]}
def crD : List ℕ := {[x.denominator for x in D.cr]}
""")
nra, sr = [], []
for i in IS:
    a, b = c[em.prv(i)], c[i]
    o.append(f"def nRa{i} : Q4 := {q(D.nRa[a][b][i])}\ndef sR{i} : Q4 := {q([D.sR[a][b][i]])}\n")
    nra.append(f"if i.val = {i} ∧ a.val = {a} ∧ b.val = {b} then iq nRa{i} r.val else")
    sr.append(f"if i.val = {i} ∧ a.val = {a} ∧ b.val = {b} then iq sR{i} 0 else")
o.append(f"""noncomputable def Dl : EIn := {{ T0.D0 with
  psi := fun x j r => g2 psiL x.val j.val r.val
  nRa := fun a b i r => {' '.join(nra)} T0.D0.nRa a b i r
  sR := fun a b i => {' '.join(sr)} T0.D0.sR a b i
  nv1 := fun x j => (nv1L.getD x.val []).getD j.val 0
  cq := fun r => (cqL.getD r.val 0 : ℚ) / (cqD.getD r.val 1 : ℚ)
  cr := fun t => (crL.getD t.val 0 : ℚ) / (crD.getD t.val 1 : ℚ) }}
def a1L : List Q4 := {L1(F.a1)}
def smL : List Q4 := {L1(F.sm)}
def amL : List Q4 := {L1(F.am)}
def l2s : List Q4 := [{q([F.l2[j].sg for j in range(63)])}]
def lys : List Q4 := [{q([F.ly[j].sg for j in range(63)])}]
def lyn : List Q4 := {L1([F.ly[j].n for j in range(63)])}
def Fl : Fwd 63 64 := ⟨fun i j => g1 a1L i.val j.val, fun _ _ => ⟨0, 0⟩, fun j => ⟨fun _ => ⟨0, 0⟩, g1 l2s 0 j.val, fun _ => ⟨0, 0⟩⟩,
  fun _ _ => ⟨0, 0⟩, fun _ _ => ⟨0, 0⟩, fun i j => g1 smL i.val j.val, fun i j => g1 amL i.val j.val, fun _ _ => ⟨0, 0⟩,
  fun j => ⟨fun _ => ⟨0, 0⟩, g1 lys 0 j.val, fun e => g1 lyn j.val e.val⟩⟩
def nalL : List Q4 := {L1(C.nal)}
def nbeL : List Q4 := {L1(C.nbe)}
def phiL : List Q4 := {L1(C.phi)}
def nFqL : List Q4 := {L1(C.nFq)}
def vhL : List Q4 := {L1(C.vh)}
def qypL : List Q4 := {L1(C.qyp)}
def nnL : List Q4 := [{q(C.nnj)}]
def Cl : ECtx := ⟨fun j r => g1 nalL j.val r.val, fun j r => g1 nbeL j.val r.val, fun j r => g1 phiL j.val r.val,
  fun j r => g1 nFqL j.val r.val, fun j t => g1 vhL j.val t.val, fun j r => g1 qypL j.val r.val, fun j => g1 nnL 0 j.val⟩
set_option profiler true
set_option profiler.threshold 500
""")

def ivl(I): return f"(⟨{I[0]}, {I[1]}⟩ : Iv)"
def il(xs): return "[" + ", ".join(f"({x})" for x in xs) + "]"
for i in IS:
    Q = em.mkPQ(P, D, F, C, c, i)
    v = vals[i]
    sc = [em.scI(P, D, F, C, c, i, j) for j in range(T)]
    rv = em.rvI(P, D, F, c, i)
    am = F.am[i]
    phib = [em.dotI(P, am, [C.phi[j][r] for j in range(T)]) for r in range(16)]
    Y = [em.iv_add(C.qyp[i][r], em.dotI(P, am, [em.iv_add(C.nFq[j][r], em.ofQ(P, D.cq[r])) for j in range(T)])) for r in range(16)]
    m = [em.mI(rq, F, i, t) for t in range(8)]
    o.append(f"""
namespace P{i}
def scL : List Q4 := [{q(sc)}]
def sc (j : Fin 63) : Iv := g1 scL 0 j.val
def rvV : ℤ := {rv}
def AlL : List Q4 := [{q(Q.Al)}]
def AhL : List Q4 := [{q(Q.Ah)}]
def hiL : List ℤ := {il(Q.hi_)}
def loL : List ℤ := {il(Q.lo_)}
def puL : List ℤ := {il(Q.pu)}
def pdL : List ℤ := {il(Q.pd)}
def devL : List ℤ := {il(Q.dev)}
def nvhL : List ℤ := {il(Q.nvh)}
def dphiL : List Q4 := {L1(Q.dphi)}
def gjL : List Q4 := [{q(Q.gj)}]
def phibL : List Q4 := [{q(phib)}]
def YL : List Q4 := [{q(Y)}]
def mL : List Q4 := [{q(m)}]
def phib (r : Fin 16) : Iv := g1 phibL 0 r.val
def Yv (r : Fin 16) : Iv := g1 YL 0 r.val
def mv (t : Fin 8) : Iv := g1 mL 0 t.val
def Ql : PQ := ⟨fun j => spI (sc j), fun j => rpI 64 rvV (Cl.nnj j) (sc j), fun j => g1 AlL 0 j.val, fun j => g1 AhL 0 j.val,
  fun j => hiL.getD j.val 0, fun j => loL.getD j.val 0, fun j => puL.getD j.val 0, fun j => pdL.getD j.val 0,
  fun j => devL.getD j.val 0, fun j r => g1 dphiL j.val r.val, fun j => nvhL.getD j.val 0, {Q.nPD}, {ivl(Q.sxl)},
  fun j => g1 gjL 0 j.val, {Q.gerr}, {ivl(Q.base)}, {Q.Lab}, {ivl(Q.ssum)}, {ivl(Q.rho2)}, {ivl(Q.sy64)}⟩
def ii : Fin 63 := {i}
theorem t_sc : ∀ j : Fin 63, scI 64 Dl Fl Cl cc ii j = sc j := by decide +kernel
theorem t_rv : rvI 64 Dl Fl cc ii = rvV := by decide +kernel
theorem t_Al : ∀ j : Fin 63, AloI 64 Ql.sp Ql.rp ii j = Ql.Al j := by decide +kernel
theorem t_Ah : ∀ j : Fin 63, AhiI 64 Ql.sp Ql.rp ii j = Ql.Ah j := by decide +kernel
theorem t_hi : ∀ j : Fin 63, hiA 64 Ql.Al Ql.Ah (sumI Ql.Al) j = Ql.hi_ j := by decide +kernel
theorem t_lo : ∀ j : Fin 63, loA 64 Ql.Al Ql.Ah (sumI Ql.Ah) j = Ql.lo_ j := by decide +kernel
theorem t_pu : ∀ j : Fin 63, max (Ql.hi_ j - (Fl.am ii j).lo) 0 = Ql.pu j := by decide +kernel
theorem t_pd : ∀ j : Fin 63, max ((Fl.am ii j).hi - Ql.lo_ j) 0 = Ql.pd j := by decide +kernel
theorem t_dev : ∀ j : Fin 63, max (Ql.pu j) (Ql.pd j) = Ql.dev j := by decide +kernel
theorem t_phib : ∀ r : Fin 16, pqPhib 64 Fl Cl ii r = phib r := by decide +kernel
theorem t_dphi : ∀ j : Fin 63, ∀ r : Fin 16, Iv.sub (Cl.phi j r) (phib r) = Ql.dphi j r := by decide +kernel
theorem t_nvh : ∀ j : Fin 63, ((mulQ (sqrtI 64 (sumI fun r => sqI 64 (Ql.dphi j r))) Dl.cQV).add (ofQ 64 (8 * Dl.cV))).hi = Ql.nvh j := by
  decide +kernel
theorem t_Y : ∀ r : Fin 16, pqY 64 Dl Fl Cl ii r = Yv r := by decide +kernel
theorem t_gj : ∀ j : Fin 63, dotI 64 Yv (Ql.dphi j) = Ql.gj j := by decide +kernel
theorem t_base : dotI 64 (Fl.am ii) Ql.gj = Ql.base := by decide +kernel
theorem t_nPD : (min (cdivI (∑ j ∈ kS ii, Ql.pu j * Ql.nvh j) (2 ^ 64))
      (cdivI (min (2 ^ 64) (min (∑ j ∈ kS ii, Ql.pu j) (∑ j ∈ kS ii, Ql.pd j)) * (kS ii |>.image Ql.nvh).max' ((kS_ne ii).image _)) (2 ^ 64)) +
    min (cdivI (∑ j ∈ kS ii, Ql.pd j * Ql.nvh j) (2 ^ 64))
      (cdivI (min (2 ^ 64) (min (∑ j ∈ kS ii, Ql.pu j) (∑ j ∈ kS ii, Ql.pd j)) * (kS ii |>.image Ql.nvh).max' ((kS_ne ii).image _)) (2 ^ 64)))
    = Ql.nPD := by decide +kernel
theorem t_sxl : Iv.sub (Fl.ly ii).sg (mulQ (ptI Ql.nPD) (1 / 8)) = Ql.sxl := by decide +kernel
theorem t_gerr : (mulQ (sqrtI 64 (Iv.mul 64 (Iv.sub (sqI 64 (Fl.ly ii).sg) (epsI 64)) (natPt 64 64))) (8 * Dl.cV)).hi = Ql.gerr := by
  decide +kernel
theorem t_Lab : max (vtxUp (kS ii) (fun j => (Ql.Ah j).lo) (fun j => (Ql.Ah j).hi) (fun j => (Ql.Al j).lo) (fun j => (Ql.Al j).hi)
      (fun j => (Ql.gj j).hi) - Ql.base.lo + cdivI (∑ j ∈ kS ii, Ql.dev j * Ql.gerr) (2 ^ 64))
    (vtxUp (kS ii) (fun j => (Ql.Ah j).lo) (fun j => (Ql.Ah j).hi) (fun j => (Ql.Al j).lo) (fun j => (Ql.Al j).hi)
      (fun j => -(Ql.gj j).lo) + Ql.base.hi + cdivI (∑ j ∈ kS ii, Ql.dev j * Ql.gerr) (2 ^ 64)) = Ql.Lab := by decide +kernel
theorem t_ssum : (Fl.ly ii).sg.add Ql.sxl = Ql.ssum := by decide +kernel
theorem t_rho2 : (Iv.mul 64 (divI 64 (Iv.mul 64 (ptI Ql.Lab) (mulQ (ptI Ql.nPD) (1 / 8)))
      (Iv.mul 64 (Iv.mul 64 (Fl.ly ii).sg Ql.ssum) (natPt 64 64))) (natPt 64 2)).add
      (divI 64 (Iv.mul 64 (ptI Ql.nPD) (ptI Ql.nPD)) (Iv.mul 64 Ql.ssum (natPt 64 64))) = Ql.rho2 := by decide +kernel
theorem t_sy64 : Iv.mul 64 (Fl.ly ii).sg (natPt 64 64) = Ql.sy64 := by decide +kernel
theorem t_m : ∀ t : Fin 8, mI W.θ0 Fl ii t = mv t := by decide +kernel
theorem t_pos : posOKm 64 Dl Fl Cl cc ii mv Ql = true := by decide +kernel
theorem t_max : (Finset.univ.image (GtIm 64 Fl Cl ii mv Ql)).max' (Finset.univ_nonempty.image _) = {v} := by decide +kernel
theorem hQ : mkPQ 64 Dl Fl Cl cc ii = Ql := by
  have h1 : (mkPQ 64 Dl Fl Cl cc ii).sp = Ql.sp := funext fun j => by rw [pq_sp, t_sc]; rfl
  have h2 : (mkPQ 64 Dl Fl Cl cc ii).rp = Ql.rp := funext fun j => by rw [pq_rp, t_sc, t_rv]; rfl
  have h3 : (mkPQ 64 Dl Fl Cl cc ii).Al = Ql.Al := funext fun j => by rw [pq_Al, h1, h2, t_Al]
  have h4 : (mkPQ 64 Dl Fl Cl cc ii).Ah = Ql.Ah := funext fun j => by rw [pq_Ah, h1, h2, t_Ah]
  have h5 : (mkPQ 64 Dl Fl Cl cc ii).hi_ = Ql.hi_ := funext fun j => by rw [pq_hi, h3, h4, t_hi]
  have h6 : (mkPQ 64 Dl Fl Cl cc ii).lo_ = Ql.lo_ := funext fun j => by rw [pq_lo, h3, h4, t_lo]
  have h7 : (mkPQ 64 Dl Fl Cl cc ii).pu = Ql.pu := funext fun j => by rw [pq_pu, h5, t_pu]
  have h8 : (mkPQ 64 Dl Fl Cl cc ii).pd = Ql.pd := funext fun j => by rw [pq_pd, h6, t_pd]
  have h9 : (mkPQ 64 Dl Fl Cl cc ii).dev = Ql.dev := funext fun j => by rw [pq_dev, h7, h8, t_dev]
  have h10 : (mkPQ 64 Dl Fl Cl cc ii).dphi = Ql.dphi := funext fun j => funext fun r => by rw [pq_dphi, t_phib, t_dphi]
  have h11 : (mkPQ 64 Dl Fl Cl cc ii).nvh = Ql.nvh := funext fun j => by rw [pq_nvh, h10, t_nvh]
  have h14 : (mkPQ 64 Dl Fl Cl cc ii).gj = Ql.gj := funext fun j => by
    rw [pq_gj, h10, show pqY 64 Dl Fl Cl ii = Yv from funext t_Y, t_gj]
  have h12 : (mkPQ 64 Dl Fl Cl cc ii).nPD = Ql.nPD := by rw [pq_nPD]; simp only [h7, h8, h11]; exact t_nPD
  have h13 : (mkPQ 64 Dl Fl Cl cc ii).sxl = Ql.sxl := by rw [pq_sxl, h12, t_sxl]
  have h15 : (mkPQ 64 Dl Fl Cl cc ii).gerr = Ql.gerr := by rw [pq_gerr, t_gerr]
  have h16 : (mkPQ 64 Dl Fl Cl cc ii).base = Ql.base := by rw [pq_base, h14, t_base]
  have h17 : (mkPQ 64 Dl Fl Cl cc ii).Lab = Ql.Lab := by rw [pq_Lab]; simp only [h3, h4, h9, h14, h15, h16]; exact t_Lab
  have h18 : (mkPQ 64 Dl Fl Cl cc ii).ssum = Ql.ssum := by rw [pq_ssum, h13, t_ssum]
  have h19 : (mkPQ 64 Dl Fl Cl cc ii).rho2 = Ql.rho2 := by rw [pq_rho2]; simp only [h12, h17, h18]; exact t_rho2
  have h20 : (mkPQ 64 Dl Fl Cl cc ii).sy64 = Ql.sy64 := by rw [pq_sy64, t_sy64]
  exact PQ.ext' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
theorem epos : Epos 64 W.θ0 Dl Fl Cl cc ii = some ({v}) := by
  rw [Epos_m 64 Dl Fl Cl cc ii mv W.θ0 t_m Ql hQ, t_max]; simp [t_pos]
end P{i}
""")
o.append("end PilotE\n")
for i in IS:
    o.append(f"#print axioms PilotE.P{i}.epos\n")
out = "".join(o)
open('lean/.lake/FC7PilotPos.lean', 'w').write(out)
print(len(out), vals)
