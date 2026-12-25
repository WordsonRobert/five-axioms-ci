import FiveAxioms.FC.VChk

/-! # FC6: R-atom checker (σ(R1), ‖cent R1‖, ln0(R1)·al), kernel side

`R1 = e0(b, j) + v1(a, i)`, `cent R1(t) = X0/2^SS + t·x1/2^sN` with `t = 1/σ1(a, i) ∈ [2^Q/hi, 2^Q/lo]`. All conditions are integer. -/

namespace FiveAxioms.FC.Tab

/-- column-list transpose of a 64-column row-list matrix. -/
def transposeL (M : List (List ℤ)) : List (List ℤ) := (List.range 64).map fun c => M.map fun row => row.getD c 0

/-- One atom. `wb/2^Q ≥ ‖x1/2^sN‖`, `[nl, nh]/2^Q ∋ ‖cent R1‖`, `[sl, sh]/2^Q ∋ σ(R1)`, then the table entries. -/
def chkRCore (Q sN SS SA SBs SBn SBa : ℕ) (RS RN RA : ℤ) (AL : List (List ℤ)) (lo hi : ℤ) (X0 x1 : List ℤ)
    (nl nh sl sh wb pS pN : ℤ) (pA : List ℤ) : Bool :=
  let D2 : ℤ := 2 ^ (2 * (SS + sN))
  let DL : ℤ := 2 ^ (SS + sN + SA)
  let Z := List.zipWith (fun u v => hi * 2 ^ sN * u + 2 ^ (Q + SS) * v) X0 x1
  let Zn := dotL Z Z
  let d := (hi - lo) * wb
  decide (0 ≤ wb) && decide (dotL x1 x1 * 2 ^ (2 * Q) ≤ wb * wb * 2 ^ (2 * sN)) &&
  decide (0 ≤ nl) && decide ((nl * lo * hi + 2 ^ Q * d) ^ 2 * D2 ≤ Zn * lo ^ 2 * 2 ^ (2 * Q)) &&
  decide (0 ≤ nh * lo * hi - 2 ^ Q * d) && decide (Zn * lo ^ 2 * 2 ^ (2 * Q) ≤ (nh * lo * hi - 2 ^ Q * d) ^ 2 * D2) &&
  decide (0 < sl) && decide (sl ≤ sh) && decide (sl * sl * 64 * 100000 ≤ nl * nl * 100000 + 64 * 2 ^ (2 * Q)) &&
  decide (nh * nh * 100000 + 64 * 2 ^ (2 * Q) ≤ sh * sh * 64 * 100000) &&
  decide ((pN - RN) * 2 ^ Q ≤ nl * 2 ^ SBn) && decide (nh * 2 ^ SBn ≤ (pN + RN) * 2 ^ Q) &&
  decide ((pS - RS) * 2 ^ Q ≤ sl * 2 ^ SBs) && decide (sh * 2 ^ SBs ≤ (pS + RS) * 2 ^ Q) &&
  (AL.zip pA).all fun (col, p) =>
    let y := dotL X0 col
    let v := dotL x1 col
    let Lh := hi * 2 ^ sN * y + 2 ^ (Q + SS) * v
    let Ll := lo * 2 ^ sN * y + 2 ^ (Q + SS) * v
    decide (|p * hi * DL * sl - Lh * 2 ^ (Q + SBa)| ≤ RA * hi * DL * sl) &&
    decide (|p * hi * DL * sh - Lh * 2 ^ (Q + SBa)| ≤ RA * hi * DL * sh) &&
    decide (|p * lo * DL * sl - Ll * 2 ^ (Q + SBa)| ≤ RA * lo * DL * sl) &&
    decide (|p * lo * DL * sh - Ll * 2 ^ (Q + SBa)| ≤ RA * lo * DL * sh)

/-- `X0 = cent64(e0(b, j))·2^dE + CC·2^dC`. -/
def mkX0 (dE dC : ℕ) (CC e : List ℤ) : List ℤ := List.zipWith (fun u c => u * 2 ^ dE + c * 2 ^ dC) (cent64 e) CC

/-- Stored `x1` rows equal their definition `cent64((g1 ⊙ cent64 e0) Wv Wo)` (transposed weights `WVT`, `WOT`). -/
def chkNX (WVT WOT : List (List ℤ)) (g : List ℤ) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ) (xs : List (ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (xj, p) =>
    unpk WB OFF 64 p == cent64 (matvecL WOT (matvecL WVT (hadL g (cent64 (vec xj.1 xj.2)))))

/-- R-atom chunk. Atom `(a, b, j)`; `x1` and the σ1 bracket are read at `a·63 + (j − 1)` (natural subtraction: `i = max(j − 1, 0)`). -/
def chkRAtoms (Q sx sN SS SA SBs SBn SBa dE dC : ℕ) (RS RN RA : ℤ) (AL : List (List ℤ)) (CC : List ℤ) (vec : ℕ → ℕ → List ℤ)
    (S : List (ℤ × ℤ)) (NX : List ℕ) (WBx : ℕ) (OFFx : ℤ) (WB : ℕ) (OFF : ℤ) (xs : List (ℕ × ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (abj, p) =>
    let n := abj.1 * 63 + (abj.2.2 - 1)
    let r := unpk WB OFF 23 p
    let lo := (S.getD n (0, 0)).1
    let hi := (S.getD n (0, 0)).2
    chkSig sx Q (cent64 (vec abj.1 (abj.2.2 - 1))) lo hi &&
    chkRCore Q sN SS SA SBs SBn SBa RS RN RA AL lo hi (mkX0 dE dC CC (vec abj.2.1 abj.2.2)) (unpk WBx OFFx 64 (NX.getD n 0))
      (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0) (r.getD 6 0) (r.drop 7)

end FiveAxioms.FC.Tab
