import FiveAxioms.FC.RChk

/-! # FC6: nEt2 checker, kernel side.
`mtCol c` is the exact column `c` of `M = diag(g2) Wq2 / 8 (I − V Vᵀ) Wk2ᵀ diag(g2)` (integers, scale 2^-SM); `chkMTc` checks the
stored 2^-SMT rounding `MT` entrywise. Pass 2 (`chkE2`) works on the certified `y = ln0(R1) · MT` records: exact integer means
and a square-root bracket of `‖Ẑ‖`, `Ẑ = 4032 y − 8 S_b − 63 S_i + S_all`. -/

namespace FiveAxioms.FC.Tab

/-- transpose of a 64 × 16 matrix (16 rows). -/
def t16 (VP : List (List ℤ)) : List (List ℤ) := (List.range 16).map fun k => VP.map fun row => row.getD k 0

/-- `Wk2` row `c` scaled by `g2_c`. -/
def wvc (G2 : List ℤ) (WK : List (List ℤ)) (c : ℕ) : List ℤ := (WK.getD c []).map fun x => G2.getD c 0 * x

/-- `(I − V Vᵀ) w`, integers: `w 2^SPV − VP (VPᵀ w)`. -/
def pvL (VP : List (List ℤ)) (SPV : ℕ) (w : List ℤ) : List ℤ :=
  List.zipWith (fun x y => x * 2 ^ SPV - y) w (matvecL VP (matvecL (t16 VP) w))

def mtCol (G2 : List ℤ) (WQ WK VP : List (List ℤ)) (SPV c : ℕ) : List ℤ := hadL G2 (matvecL WQ (pvL VP SPV (wvc G2 WK c)))

def chkMTc (G2 : List ℤ) (WQ WK VP : List (List ℤ)) (SPV SM SMT : ℕ) (MT : List (List ℤ)) (c : ℕ) : Bool :=
  let col := mtCol G2 WQ WK VP SPV c
  (MT.getD c []).length == 64 && col.length == 64 &&
  (List.range 64).all fun e => decide (2 * |(MT.getD c []).getD e 0 * 2 ^ SM - col.getD e 0 * 2 ^ SMT| ≤ 2 ^ SM)

/-- elementwise sum of a list of rows (64 wide). -/
def sumL (Ls : List (List ℤ)) : List ℤ := Ls.foldr (fun l acc => List.zipWith (· + ·) l acc) (List.replicate 64 0)

/-- the `y` part of an E record. -/
def yE (WB : ℕ) (OFF : ℤ) (E : List ℕ) (n : ℕ) : List ℤ := (unpk WB OFF 71 (E.getD n 0)).drop 7

/-- partial sums `S_ab = Σ_i y(a, b, i)`, row `8 a + b`. -/
def chkSab (WB : ℕ) (OFF : ℤ) (E : List ℕ) (Sab : List (List ℤ)) (a b : ℕ) : Bool :=
  Sab.getD (8 * a + b) [] == sumL ((List.range 63).map fun i => yE WB OFF E (504 * a + 63 * b + i))

def chkSb (Sab Sb : List (List ℤ)) (b : ℕ) : Bool := Sb.getD b [] == sumL ((List.range 8).map fun a => Sab.getD (8 * a + b) [])

def chkSi (WB : ℕ) (OFF : ℤ) (E : List ℕ) (Si : List (List ℤ)) (i : ℕ) : Bool :=
  Si.getD i [] == sumL ((List.range 8).map fun a => sumL ((List.range 8).map fun b => yE WB OFF E (504 * a + 63 * b + i)))

def chkSa (Sb : List (List ℤ)) (Sa : List ℤ) : Bool := Sa == sumL ((List.range 8).map fun b => Sb.getD b [])

def zHat (Sb Si : List (List ℤ)) (Sa y : List ℤ) (b i : ℕ) : List ℤ :=
  (List.range 64).map fun c => 4032 * y.getD c 0 - 8 * (Sb.getD b []).getD c 0 - 63 * (Si.getD i []).getD c 0 + Sa.getD c 0

/-- pass 2 for atom `(a, b, i)`: `‖Ẑ‖ / (4032 · 2^SBy) ∈ [nzl, nzh] / 2^Q`, then the frozen radius covers it plus `32 ε`,
`ε = RY / 2^SBy + 2^-75`. -/
def chkE2 (Q SBy SBe : ℕ) (RE RY : ℤ) (Sb Si : List (List ℤ)) (Sa y : List ℤ) (b i : ℕ) (nzl nzh pE : ℤ) : Bool :=
  let N := dotL (zHat Sb Si Sa y b i) (zHat Sb Si Sa y b i)
  let D : ℤ := 4032 ^ 2 * 2 ^ (2 * SBy)
  let ER : ℤ := 32 * (RY * 2 ^ 75 + 2 ^ SBy) * 2 ^ (SBe + Q)
  decide (0 ≤ nzl) && decide (0 ≤ nzh) && decide (nzl ^ 2 * D ≤ N * 2 ^ (2 * Q)) && decide (N * 2 ^ (2 * Q) ≤ nzh ^ 2 * D) &&
  decide ((pE - RE) * 2 ^ (Q + SBy + 75) ≤ nzl * 2 ^ (SBe + SBy + 75) - ER) &&
  decide (nzh * 2 ^ (SBe + SBy + 75) + ER ≤ (pE + RE) * 2 ^ (Q + SBy + 75))

def chkE2Atoms (Q SBy SBe : ℕ) (RE RY : ℤ) (Sb Si : List (List ℤ)) (Sa : List ℤ) (WB : ℕ) (OFF : ℤ) (E : List ℕ)
    (WB2 : ℕ) (OFF2 : ℤ) (xs : List (ℕ × ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (abi, p) =>
    let r := unpk WB2 OFF2 3 p
    chkE2 Q SBy SBe RE RY Sb Si Sa (yE WB OFF E (504 * abi.1 + 63 * abi.2.1 + abi.2.2)) abi.2.1 abi.2.2
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)

/-- pass 1: `chkRAtoms` with 71-wide records (`y` has 64 entries). -/
def chkEAtoms (Q sx sN SS SA SBs SBn SBa dE dC : ℕ) (RS RN RA : ℤ) (AL : List (List ℤ)) (CC : List ℤ) (vec : ℕ → ℕ → List ℤ)
    (S : List (ℤ × ℤ)) (NX : List ℕ) (WBx : ℕ) (OFFx : ℤ) (WB : ℕ) (OFF : ℤ) (xs : List (ℕ × ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (abj, p) =>
    let n := abj.1 * 63 + (abj.2.2 - 1)
    let r := unpk WB OFF 71 p
    let lo := (S.getD n (0, 0)).1
    let hi := (S.getD n (0, 0)).2
    chkSig sx Q (cent64 (vec abj.1 (abj.2.2 - 1))) lo hi &&
    chkRCore Q sN SS SA SBs SBn SBa RS RN RA AL lo hi (mkX0 dE dC CC (vec abj.2.1 abj.2.2)) (unpk WBx OFFx 64 (NX.getD n 0))
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0) (r.getD 6 0) (r.drop 7)

end FiveAxioms.FC.Tab
