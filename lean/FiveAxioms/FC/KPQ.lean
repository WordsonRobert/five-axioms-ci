import FiveAxioms.FC.EInst

/-! # FC7: unfolding lemmas for the per-position record `mkPQ`

Each field of `mkPQ P D F C c i` is restated through the other fields (and cheap inputs), so that a kernel audit can
replace fields by checked literals one stage at a time instead of reducing `mkPQ` in one piece (the kernel shares no
work between the `let`s, and the one-piece reduction exceeds 10 GB at i = 28). -/

namespace FiveAxioms.FC.Ev

open Finset FiveAxioms.X FiveAxioms.FC.Tab FiveAxioms.FC

variable (P : ℕ) (D : EIn) (F : Fwd 63 64) (C : ECtx) (c : Fin 63 → Fin 8) (i : Fin 63)

/-- the readout-free part `Y` of the gain (an internal `let` of `mkPQ`). -/
def pqY (r : Fin 16) : Iv := (C.qyp i r).add (dotI P (F.am i) (fun j => (C.nFq j r).add (ofQ P (D.cq r))))

/-- the row mean of `φ` (an internal `let` of `mkPQ`). -/
def pqPhib (r : Fin 16) : Iv := dotI P (F.am i) (fun j => C.phi j r)

theorem pq_sp (j : Fin 63) : (mkPQ P D F C c i).sp j = spI (scI P D F C c i j) := by
  simp [mkPQ, memo1_eq]
theorem pq_rp (j : Fin 63) : (mkPQ P D F C c i).rp j = rpI P (rvI P D F c i) (C.nnj j) (scI P D F C c i j) := by
  simp [mkPQ, memo1_eq]
theorem pq_Al (j : Fin 63) : (mkPQ P D F C c i).Al j = AloI P (mkPQ P D F C c i).sp (mkPQ P D F C c i).rp i j := by
  simp [mkPQ, memo1_eq]
theorem pq_Ah (j : Fin 63) : (mkPQ P D F C c i).Ah j = AhiI P (mkPQ P D F C c i).sp (mkPQ P D F C c i).rp i j := by
  simp [mkPQ, memo1_eq]
theorem pq_hi (j : Fin 63) : (mkPQ P D F C c i).hi_ j =
    hiA P (mkPQ P D F C c i).Al (mkPQ P D F C c i).Ah (sumI (mkPQ P D F C c i).Al) j := by
  simp [mkPQ, memo1_eq]
theorem pq_lo (j : Fin 63) : (mkPQ P D F C c i).lo_ j =
    loA P (mkPQ P D F C c i).Al (mkPQ P D F C c i).Ah (sumI (mkPQ P D F C c i).Ah) j := by
  simp [mkPQ, memo1_eq]
theorem pq_pu (j : Fin 63) : (mkPQ P D F C c i).pu j = max ((mkPQ P D F C c i).hi_ j - (F.am i j).lo) 0 := by
  simp [mkPQ, memo1_eq]
theorem pq_pd (j : Fin 63) : (mkPQ P D F C c i).pd j = max ((F.am i j).hi - (mkPQ P D F C c i).lo_ j) 0 := by
  simp [mkPQ, memo1_eq]
theorem pq_dev (j : Fin 63) : (mkPQ P D F C c i).dev j = max ((mkPQ P D F C c i).pu j) ((mkPQ P D F C c i).pd j) := by
  simp [mkPQ, memo1_eq]
theorem pq_dphi (j : Fin 63) (r : Fin 16) : (mkPQ P D F C c i).dphi j r = Iv.sub (C.phi j r) (pqPhib P F C i r) := by
  simp [mkPQ, memo1_eq, memo2_eq, pqPhib]
theorem pq_nvh (j : Fin 63) : (mkPQ P D F C c i).nvh j =
    ((mulQ (sqrtI P (sumI fun r => sqI P ((mkPQ P D F C c i).dphi j r))) D.cQV).add (ofQ P (8 * D.cV))).hi := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_gj (j : Fin 63) : (mkPQ P D F C c i).gj j = dotI P (pqY P D F C i) ((mkPQ P D F C c i).dphi j) := by
  simp [mkPQ, memo1_eq, memo2_eq]; rfl
theorem pq_base : (mkPQ P D F C c i).base = dotI P (F.am i) (mkPQ P D F C c i).gj := by
  simp [mkPQ, memo1_eq, memo2_eq]

theorem pq_nPD : (mkPQ P D F C c i).nPD =
    let Q := mkPQ P D F C c i
    let S := kS i
    let tv := min (2 ^ P) (min (∑ j ∈ S, Q.pu j) (∑ j ∈ S, Q.pd j))
    let mv := (S.image Q.nvh).max' ((kS_ne i).image _)
    min (cdivI (∑ j ∈ S, Q.pu j * Q.nvh j) (2 ^ P)) (cdivI (tv * mv) (2 ^ P)) +
      min (cdivI (∑ j ∈ S, Q.pd j * Q.nvh j) (2 ^ P)) (cdivI (tv * mv) (2 ^ P)) := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_sxl : (mkPQ P D F C c i).sxl = Iv.sub (F.ly i).sg (mulQ (ptI (mkPQ P D F C c i).nPD) (1 / 8)) := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_gerr : (mkPQ P D F C c i).gerr =
    (mulQ (sqrtI P (Iv.mul P (Iv.sub (sqI P (F.ly i).sg) (epsI P)) (natPt P 64))) (8 * D.cV)).hi := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_Lab : (mkPQ P D F C c i).Lab =
    let Q := mkPQ P D F C c i
    let S := kS i
    let dg := cdivI (∑ j ∈ S, Q.dev j * Q.gerr) (2 ^ P)
    let vu := vtxUp S (fun j => (Q.Ah j).lo) (fun j => (Q.Ah j).hi) (fun j => (Q.Al j).lo) (fun j => (Q.Al j).hi)
      (fun j => (Q.gj j).hi)
    let vd := vtxUp S (fun j => (Q.Ah j).lo) (fun j => (Q.Ah j).hi) (fun j => (Q.Al j).lo) (fun j => (Q.Al j).hi)
      (fun j => -(Q.gj j).lo)
    max (vu - Q.base.lo + dg) (vd + Q.base.hi + dg) := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_ssum : (mkPQ P D F C c i).ssum = (F.ly i).sg.add (mkPQ P D F C c i).sxl := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_rho2 : (mkPQ P D F C c i).rho2 =
    let Q := mkPQ P D F C c i
    let sy := (F.ly i).sg
    let ds := mulQ (ptI Q.nPD) (1 / 8)
    (Iv.mul P (divI P (Iv.mul P (ptI Q.Lab) ds) (Iv.mul P (Iv.mul P sy Q.ssum) (natPt P 64))) (natPt P 2)).add
      (divI P (Iv.mul P (ptI Q.nPD) (ptI Q.nPD)) (Iv.mul P Q.ssum (natPt P 64))) := by
  simp [mkPQ, memo1_eq, memo2_eq]
theorem pq_sy64 : (mkPQ P D F C c i).sy64 = Iv.mul P (F.ly i).sg (natPt P 64) := by
  simp [mkPQ, memo1_eq, memo2_eq]

/-- extensionality of `PQ`. -/
theorem PQ.ext' {Q Q' : PQ} (h1 : Q.sp = Q'.sp) (h2 : Q.rp = Q'.rp) (h3 : Q.Al = Q'.Al) (h4 : Q.Ah = Q'.Ah)
    (h5 : Q.hi_ = Q'.hi_) (h6 : Q.lo_ = Q'.lo_) (h7 : Q.pu = Q'.pu) (h8 : Q.pd = Q'.pd) (h9 : Q.dev = Q'.dev)
    (h10 : Q.dphi = Q'.dphi) (h11 : Q.nvh = Q'.nvh) (h12 : Q.nPD = Q'.nPD) (h13 : Q.sxl = Q'.sxl) (h14 : Q.gj = Q'.gj)
    (h15 : Q.gerr = Q'.gerr) (h16 : Q.base = Q'.base) (h17 : Q.Lab = Q'.Lab) (h18 : Q.ssum = Q'.ssum)
    (h19 : Q.rho2 = Q'.rho2) (h20 : Q.sy64 = Q'.sy64) : Q = Q' := by
  cases Q; cases Q'; simp only at *; subst_vars; rfl

/-! ### the readout `mI` as a parameter -/

section mpar
variable (m : Fin 8 → Iv) (θ : L3W 8 63 64) (Q : PQ)

def wvIm (t : Fin 8) (j : Fin 63) : Iv := Iv.sub (C.vh j t) (Iv.mul P (m t) (divI P (Q.gj j) Q.sy64))

def werrIm (t : Fin 8) : ℤ := cdivI ((absI (divI P (m t) Q.sy64)).hi * Q.gerr) (2 ^ P)

def UtIm (t : Fin 8) : ℤ :=
  let S := kS i
  let wv := memo1 (wvIm P C m Q t)
  let basew := dotI P (F.am i) wv
  let UL := fun j => (Q.Ah j).lo
  let UH := fun j => (Q.Ah j).hi
  let LL := fun j => (Q.Al j).lo
  let LH := fun j => (Q.Al j).hi
  let upv := min (lpB P S (kS_ne i) (fun j => (wv j).hi) Q.lo_ Q.hi_) (vtxUp S UL UH LL LH (fun j => (wv j).hi))
  let dnv := min (lpB P S (kS_ne i) (fun j => -(wv j).lo) Q.lo_ Q.hi_) (vtxUp S UL UH LL LH (fun j => -(wv j).lo))
  let de := cdivI (∑ j ∈ S, Q.dev j * werrIm P m Q t) (2 ^ P)
  max (upv - basew.lo + de) (dnv + basew.hi + de)

def GtIm (t : Fin 8) : ℤ := (divI P ((ptI (UtIm P F C i m Q t)).add (Iv.mul P (absI (m t)) Q.rho2)) Q.sxl).hi

def posOKm : Bool :=
  let S := kS i
  let UL := fun j => (Q.Ah j).lo
  let LL := fun j => (Q.Al j).lo
  decide (0 < (D.sR (c (prv i)) (c i) i).lo) && decide (0 < Q.sxl.lo) && decide (0 < Q.sy64.lo) &&
    decide (0 < (Iv.mul P (Iv.mul P (F.ly i).sg Q.ssum) (natPt P 64)).lo) && decide (0 < (Iv.mul P Q.ssum (natPt P 64)).lo) &&
    vtxOK S UL LL (fun j => (Q.gj j).hi) && vtxOK S UL LL (fun j => -(Q.gj j).lo) &&
    decide (∀ t : Fin 8, vtxOK S UL LL (fun j => (wvIm P C m Q t j).hi) = true ∧
      vtxOK S UL LL (fun j => -(wvIm P C m Q t j).lo) = true)

theorem posOK_m : posOK P θ D F C Q c i = posOKm P D F C c i (fun t => mI θ F i t) Q := rfl
theorem GtI_m (t : Fin 8) : GtI P θ F C Q i t = GtIm P F C i (fun t => mI θ F i t) Q t := rfl

/-- `Epos` with the readout as a parameter. -/
theorem Epos_m (hm : ∀ t, mI θ F i t = m t) (Q' : PQ) (hQ : mkPQ P D F C c i = Q') :
    Epos P θ D F C c i =
      if posOKm P D F C c i m Q' then some ((Finset.univ.image (GtIm P F C i m Q')).max' (Finset.univ_nonempty.image _))
      else none := by
  have hm' : (fun t => mI θ F i t) = m := funext hm
  have hG : GtI P θ F C Q' i = GtIm P F C i m Q' := funext fun t => by rw [GtI_m, hm']
  have hP : posOK P θ D F C Q' c i = posOKm P D F C c i m Q' := by rw [posOK_m, hm']
  unfold Epos
  simp only [hQ, hP, hG]

end mpar

end FiveAxioms.FC.Ev
