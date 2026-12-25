import FiveAxioms.L2BDefs

/-! # A10 L2-B kernel checker (computable; evaluated only by `decide +kernel`)

Integer mirror of `fiveax/explain/l2b_cert.py` (explain/L2B_DESIGN.md, addendum K). A *box* `⟨c, r⟩` at scale `2^-P` stands for the real
vectors `x` with `|x_e − c_e/2^P| ≤ r/2^P` for every coordinate. Exact 64-dimensional integer dots use Kronecker packing: with
`a_e = c_e + OFF ∈ (0, 2^31)`, `packF c = ∑ a_e B^e` and `packR c' = ∑ a'_e B^(63−e)` (`B = 2^SL`), the digit of `B^63` in their
product is `∑ a_e a'_e`, from which `kdot` removes the offsets. -/

namespace FiveAxioms.X.L2B

/-- Box precision. -/
def P : ℕ := 26
/-- Kronecker offset and slot width. -/
def OFF : ℤ := 2 ^ 30
def SL : ℕ := 76

/-- Positional pack `∑ (c_e + OFF) 2^(SL·e)`. -/
def packF : List ℤ → ℕ
  | [] => 0
  | c :: cs => (c + OFF).toNat + 2 ^ SL * packF cs

/-- Reversed pack (for the second argument of a dot). -/
def packR (cs : List ℤ) : ℕ := packF cs.reverse

/-- `∑ x_e y_e` from the packs `X = packF x`, `Y = packR y` and the sums `sx = ∑ x`, `sy = ∑ y` (64 coordinates). -/
def kdot (X Y : ℕ) (sx sy : ℤ) : ℤ :=
  (((X * Y) / 2 ^ (SL * 63) % 2 ^ SL : ℕ) : ℤ) - OFF * (sx + sy) - 64 * OFF ^ 2

/-- A packed box: pack, coordinate sum, coordinate ℓ₁ norm, radius. -/
structure PB where
  p : ℕ
  s : ℤ
  n : ℤ
  r : ℤ
deriving DecidableEq, Repr

/-- Interval (scale `P`) of `∑ x_e y_e` for `x` in the box of `x` (positional) and `y` in the box of `y` (reversed). -/
def bdot (x y : PB) : Iv :=
  let D := kdot x.p y.p x.s y.s
  let R := x.r * y.n + x.n * y.r + 64 * x.r * y.r
  ⟨fdivP P (D - R), cdivP P (D + R)⟩

/-- A box with explicit centre coordinates. -/
structure Bx where
  c : List ℤ
  r : ℤ
deriving DecidableEq, Repr

def lsum (l : List ℤ) : ℤ := l.foldl (· + ·) 0
def labs (l : List ℤ) : ℤ := l.foldl (fun s x => s + |x|) 0
def lmax (l : List ℤ) : ℤ := l.foldl max 0

def Bx.pF (b : Bx) : PB := ⟨packF b.c, lsum b.c, labs b.c, b.r⟩
def Bx.pR (b : Bx) : PB := ⟨packR b.c, lsum b.c, labs b.c, b.r⟩

/-- Range and shape of a box (needed by the Kronecker identity). -/
def Bx.ok (b : Bx) : Bool := b.c.length == 64 && b.c.all (fun x => decide (-OFF < x ∧ x < OFF)) && decide (0 ≤ b.r)

/-- Per-coordinate intervals to one box: centre `⌊(lo+hi)/2⌋`, radius the largest distance. -/
def ivBox (l : List Iv) : Bx :=
  let cs := l.map fun I => (I.lo + I.hi) / 2
  ⟨cs, lmax (List.zipWith (fun I c => max (I.hi - c) (c - I.lo)) l cs)⟩

/-- `y_f = ∑_e x_e M[e,f]`, the columns of `M` given as reversed packed boxes. -/
def matvec (x : Bx) (cols : List PB) : Bx := let xp := x.pF; ivBox (cols.map (bdot xp))

/-- Centring `x − mean x` (64 coordinates). -/
def cent (b : Bx) : Bx := let m := lsum b.c / 64; ⟨b.c.map (· - m), 2 * b.r + 1⟩

def add (x y : Bx) : Bx := ⟨List.zipWith (· + ·) x.c y.c, x.r + y.r⟩
def sub (x y : Bx) : Bx := ⟨List.zipWith (· - ·) x.c y.c, x.r + y.r⟩

/-- Elementwise product. -/
def emul (x y : Bx) : Bx :=
  ⟨List.zipWith (fun a b => fdivP P (a * b)) x.c y.c,
   lmax (List.zipWith (fun a b => cdivP P (|a| * y.r + x.r * |b| + x.r * y.r)) x.c y.c) + 1⟩

/-- A scalar interval as a constant box. -/
def scalBox (I : Iv) : Bx := let c := (I.lo + I.hi) / 2; ⟨List.replicate 64 c, max (I.hi - c) (c - I.lo)⟩

/-- `x / N` for a positive integer `N`: centre `⌊c/N⌋`, radius `⌈r/N⌉ + 1`. -/
def divN (x : Bx) (N : ℤ) : Bx := ⟨x.c.map (· / N), -((-x.r) / N) + 1⟩

/-- `[1/hi, 1/lo]` at scale `P` for `0 < lo ≤ hi`. -/
def recip (lo hi : ℤ) : Iv := ⟨2 ^ (2 * P) / hi, -((-(2 ^ (2 * P) : ℤ)) / lo)⟩

/-- Bounds on `N/s` for `N ∈ [Nl, Nh]`, `0 < L ≤ s ≤ U`; both numerator signs. -/
def ratio (Nl Nh L U : ℤ) : Iv :=
  ⟨if Nl ≤ 0 then (Nl * 2 ^ P) / L else (Nl * 2 ^ P) / U,
   if 0 ≤ Nh then -((-(Nh * 2 ^ P)) / L) else -((-(Nh * 2 ^ P)) / U)⟩

/-- `⌊n · 2^P / 2^s⌋`: an exact dyadic `n / 2^s` rounded down to scale `P`. -/
def scaleTo (n : ℤ) (s : ℕ) : ℤ := if P ≤ s then n / 2 ^ (s - P) else n * 2 ^ (P - s)

/-- λ at the internal scale `2^-P`, rounded up from the A8 table (scale `2^-30`). -/
def lamI (l30 : ℤ) : ℤ := -((-l30) / 2 ^ (30 - P))

/-- Largest element (`0` for the empty list); used where the Python mirror takes a max over a non-empty set or returns `0`. -/
def lmaxNE : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl max x
def lminNE : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl min x

/-! ## Data -/

/-- Hints of one grid atom `(a, b, j)`: packed boxes and denominator scalars. -/
structure AH where
  qm : PB
  wk : PB
  pkF : PB
  pkR : PB
  kv : PB
  wq : PB
  aq : PB
  ak : PB
  slo : ℤ
  shi : ℤ
  maxd : ℤ
  pkn : ℤ
  sup : ℤ
  llo : ℤ
  lm : ℤ
  bk : ℕ
deriving DecidableEq, Repr

/-- Hints of one vertex `(t, k)`: `P v1` (both packs), `AQv`, `AKv`. -/
structure VH where
  pvF : PB
  pvR : PB
  aqv : PB
  akv : PB
deriving DecidableEq, Repr

/-- Per-atom summary hints. Each list is indexed by a position `p < 63` and holds the max (`H`) or min (`L`) over `V(p)` (`0` if empty): as a query, max/min over `t` of `⟨wK, P v(t,k)⟩` and of
`⟨AQ, AKv(t,k)⟩`; as a key, max/min over `t` of `⟨P v(t,k), wQ⟩` and of `⟨AQv(t,k), AK⟩`. -/
structure AS where
  tkH : List ℤ
  tkL : List ℤ
  gkH : List ℤ
  gkL : List ℤ
  tqH : List ℤ
  tqL : List ℤ
  g2H : List ℤ
  g2L : List ℤ
deriving DecidableEq, Repr

/-- Per-vertex summary hints for `w`, indexed by `p` (max/min over `V(p)`): over `t`, max of `⟨AQv(t,k), AKv w⟩.hi`, min of its `.lo` (column), and max/min of
`⟨AQv w, AKv(t,k)⟩` (row). -/
structure VS where
  cH : List ℤ
  cL : List ℤ
  rH : List ℤ
  rL : List ℤ
deriving DecidableEq, Repr

/-- Per-row hints for query position `i`, indexed by `p` (max/min over `w ∈ V(p)`): over `t` and `v ∈ V(i)`, max/min of `⟨AQv v, AKv(t,k)⟩`. -/
structure RS where
  m1H : List ℤ
  m1L : List ℤ
deriving DecidableEq, Repr

/-- L2-B data on top of the A8 layer-1 data `l1`: exact integer weights (with their scales), packed weight columns/rows, the LN2
affine boxes, vertex and atom hints, the read-off query boxes, and the cell table. -/
structure L2Data where
  l1 : L1Data 8 63 64
  sv : ℕ
  so : ℕ
  sg : ℕ
  sb : ℕ
  sq : ℕ
  sk : ℕ
  vI : List (List ℤ)
  oI : List (List ℤ)
  gI : List ℤ
  bI : List ℤ
  qI : List (List ℤ)
  kI : List (List ℤ)
  ovC : List PB
  qC : List PB
  kC : List PB
  qR : List PB
  kR : List PB
  g2 : Bx
  b2 : Bx
  vh : List (List VH)
  ah : List (List AH)
  qpos : List Bx
  qtok : List Bx
  as_ : List (List AS)
  vs : List (List VS)
  rs : List RS
  dhat : List (List (List ℤ))
  /-- Per-atom query-box hints `qvh[j][a*8+b]` (verified by `chkAtom` against the recomputed chain). -/
  qvh : List (List Bx)

namespace L2Data
variable (D : L2Data)

def wget (M : List (List ℤ)) (a f : ℕ) : ℤ := (M.getD a []).getD f 0

/-- Weight column/row boxes (radius 1) recomputed from the exact integers. -/
def ovI (e f : ℕ) : ℤ := lsum ((List.range 64).map fun h => wget D.vI e h * wget D.oI h f)
def ovBox (f : ℕ) : Bx := ⟨(List.range 64).map fun e => scaleTo (D.ovI e f) (D.sv + D.so), 1⟩
def qBox (f : ℕ) : Bx := ⟨(List.range 64).map fun e => scaleTo (wget D.qI e f) (D.sq + 3), 1⟩
def kBox (f : ℕ) : Bx := ⟨(List.range 64).map fun e => scaleTo (wget D.kI e f) D.sk, 1⟩
def qRBox (e : ℕ) : Bx := ⟨(List.range 64).map fun f => scaleTo (wget D.qI e f) (D.sq + 3), 1⟩
def kRBox (e : ℕ) : Bx := ⟨(List.range 64).map fun f => scaleTo (wget D.kI e f) D.sk, 1⟩
def g2Box : Bx := ⟨(List.range 64).map fun e => scaleTo (D.gI.getD e 0) D.sg, 1⟩
def b2Box : Bx := ⟨(List.range 64).map fun e => scaleTo (D.bI.getD e 0) D.sb, 1⟩

/-- Column/row `f` of every packed weight list (`f < 64`): the hint is the pack of the recomputed box, and the box is in range. -/
def chkCol (f : ℕ) : Bool :=
  decide (D.ovC.getD f ⟨0, 0, 0, 0⟩ = (D.ovBox f).pR) && (D.ovBox f).ok &&
  decide (D.qC.getD f ⟨0, 0, 0, 0⟩ = (D.qBox f).pR) && (D.qBox f).ok &&
  decide (D.kC.getD f ⟨0, 0, 0, 0⟩ = (D.kBox f).pR) && (D.kBox f).ok &&
  decide (D.qR.getD f ⟨0, 0, 0, 0⟩ = (D.qRBox f).pR) && (D.qRBox f).ok &&
  decide (D.kR.getD f ⟨0, 0, 0, 0⟩ = (D.kRBox f).pR) && (D.kRBox f).ok
def chkG : Bool :=
  decide (D.g2 = D.g2Box) && decide (D.b2 = D.b2Box) && D.g2.ok && D.b2.ok && D.ovC.length == 64 && D.qC.length == 64 &&
  D.kC.length == 64 && D.qR.length == 64 && D.kR.length == 64

/-- LN1 output box of `(t, k)` from the A8 intervals (scale `2^-24` → `2^-26`). -/
def uBox (t k : ℕ) : Bx :=
  let l := (D.l1.ul ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨k % 63, Nat.mod_lt _ (by norm_num)⟩)
  ⟨l.map (fun I => (I.lo + I.hi) * 2), lmax (l.map fun I => max (I.hi * 4 - (I.lo + I.hi) * 2) ((I.lo + I.hi) * 2 - I.lo * 4))⟩

def v1Box (t k : ℕ) : Bx := matvec (D.uBox t k) D.ovC

/-- Vertex boxes. -/
def vBoxes (t k : ℕ) : Bx × Bx × Bx :=
  let pv := cent (D.v1Box t k); let g := emul pv D.g2
  (pv, matvec g D.qC, matvec g D.kC)

def vget (t k : ℕ) : VH := (D.vh.getD t []).getD k ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def chkVert (t k : ℕ) : Bool :=
  let (pv, aq, ak) := D.vBoxes t k; let h := D.vget t k
  (D.uBox t k).ok && (emul pv D.g2).ok && pv.ok && aq.ok && ak.ok && decide (h.pvF = pv.pF) && decide (h.pvR = pv.pR) && decide (h.aqv = aq.pF) && decide (h.akv = ak.pR)

/-- Embedding box of token `b` at position `j`. -/
def e0Box (b j : ℕ) : Bx :=
  ⟨(List.range 64).map fun e => scaleTo (D.l1.eI ⟨b % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨e % 64, Nat.mod_lt _ (by norm_num)⟩ +
      D.l1.pI ⟨j % 63, Nat.mod_lt _ (by norm_num)⟩ ⟨e % 64, Nat.mod_lt _ (by norm_num)⟩) D.l1.sx, 1⟩

/-- Per-atom boxes of the grid atom `(a, b, j)` given the sbar hints: (Pκ, Qv, Kv, AQ, AK, wK, wQ). -/
structure Chain where
  ell : Bx
  g : Bx
  pk : Bx
  qv : Bx
  kv : Bx
  aq : Bx
  ak : Bx
  wk : Bx
  wq : Bx

def chain (a b j : ℕ) (slo shi : ℤ) : Chain :=
  let kap := add (D.e0Box b j) (D.v1Box a (j - 1))
  let pk := cent kap
  let nbar := emul pk (scalBox (recip slo shi))
  let ell := add (emul nbar D.g2) D.b2
  let qv := matvec ell D.qC; let kv := matvec ell D.kC
  let g := emul pk D.g2
  ⟨ell, g, pk, qv, kv, matvec g D.qC, matvec g D.kC, emul (matvec qv D.kR) D.g2, emul (matvec kv D.qR) D.g2⟩

def aget (j a b : ℕ) : AH :=
  (D.ah.getD j []).getD (a * 8 + b) ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩

def qM (b i : ℕ) : Bx := add (D.qtok.getD b ⟨[], 0⟩) (D.qpos.getD i ⟨[], 0⟩)

/-- Vertex set `V(j) = {(t, k) : k ≤ j, k ≠ j − 1}` (empty at `j = 0`), as (t, k) pairs. -/
def vset (j : ℕ) : List (ℕ × ℕ) :=
  if j = 0 then [] else (List.range 8).flatMap fun t => ((List.range (j + 1)).filter (· ≠ j - 1)).map fun k => (t, k)

def lam (a b j : ℕ) : ℤ :=
  if j = 0 then 0 else lamI (D.l1.lam ⟨a % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨j % 63, Nat.mod_lt _ (by norm_num)⟩)

/-- Denominator scalars of atom `(a, b, j)` from its hints: `(n2, dneg, md2)`. -/
def dens (a _b j : ℕ) (h : AH) : Iv × ℤ × ℤ :=
  let n2 := bdot h.pkF h.pkR
  let bv := D.vget a (j - 1)
  let gb := bdot bv.pvF h.pkR
  let vs := vset j
  let dneg := max 0 (lmaxNE (vs.map fun (t, k) => gb.hi - (bdot (D.vget t k).pvF h.pkR).lo))
  let vbb := bdot bv.pvF bv.pvR
  let md2 := max 0 (lmaxNE (vs.map fun (t, k) => let w := D.vget t k
    (bdot w.pvF w.pvR).hi - 2 * (bdot w.pvF bv.pvR).lo + vbb.hi))
  (n2, dneg, md2)

def Llo (a b j : ℕ) (h : AH) : ℤ :=
  let (n2, dneg, _) := D.dens a b j h
  let Lnum := n2.lo - cdivP P (D.lam a b j * dneg)
  if 0 < Lnum then (Lnum * 2 ^ P) / (64 * h.shi) else 0

/-- Query-box hint of atom `(a, b, j)`. -/
def qvOf (a b j : ℕ) : Bx := (D.qvh.getD j []).getD (a * 8 + b) ⟨[], 0⟩

/-- Checks for atom `(a, b, j)`: recomputed boxes equal the hints, and the scalar hints satisfy their defining inequalities. -/
def chkAtom (a b j : ℕ) : Bool :=
  let h := D.aget j a b
  let C := D.chain a b j h.slo h.shi
  let qm := sub C.qv (D.qM b j)
  let (n2, _, md2) := D.dens a b j h
  let rad := h.pkn + cdivP P (D.lam a b j * h.maxd)
  C.ell.ok && C.g.ok && C.pk.ok && C.qv.ok && C.kv.ok && C.aq.ok && C.ak.ok && C.wk.ok && C.wq.ok && qm.ok &&
  decide (h.pkF = C.pk.pF) && decide (h.pkR = C.pk.pR) && decide (h.kv = C.kv.pR) && decide (h.qm = qm.pF) &&
  decide (h.wk = C.wk.pF) && decide (h.wq = C.wq.pR) && decide (h.aq = C.aq.pF) && decide (h.ak = C.ak.pR) &&
  decide (0 < h.slo) && decide (6400000 * h.slo ^ 2 ≤ 100000 * n2.lo * 2 ^ P + 64 * 2 ^ (2 * P)) &&
  decide (100000 * n2.hi * 2 ^ P + 64 * 2 ^ (2 * P) ≤ 6400000 * h.shi ^ 2) &&
  decide (0 ≤ h.maxd) && decide (md2 * 2 ^ P ≤ h.maxd ^ 2) && decide (0 ≤ h.pkn) && decide (max n2.hi 0 * 2 ^ P ≤ h.pkn ^ 2) &&
  decide (0 < h.sup) && decide (100000 * rad ^ 2 + 64 * 2 ^ (2 * P) ≤ 6400000 * h.sup ^ 2) &&
  decide (h.llo = D.Llo a b j h) && decide (0 < h.llo) && decide (h.lm = D.lam a b j) &&
  decide (h.bk = bkt (lamP (D.l1.lam ⟨a % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨j % 63, Nat.mod_lt _ (by norm_num)⟩))) &&
  decide (D.qvOf a b j = C.qv)

def bsum (l : List Bx) : Bx := l.foldl add ⟨List.replicate 64 0, 0⟩
def bscale (k : ℤ) (x : Bx) : Bx := ⟨x.c.map (k * ·), k * x.r⟩

/-- The read-off query boxes: `qpos[i] = (∑_{a,b} Q2)/64`, `qtok[b] = (8 ∑_{a,i} Q2[·,b,·] − ∑ Q2)/4032`. -/
def chkQM : Bool :=
  let pos := (List.range 63).map fun i => divN (bsum ((List.range 64).map fun n => D.qvOf (n / 8) (n % 8) i)) 64
  let tb := (List.range 8).map fun b => bsum ((List.range 504).map fun n => D.qvOf (n / 63) b (n % 63))
  let tot := bsum tb
  let tok := tb.map fun x => divN (sub (bscale 8 x) tot) 4032
  decide (D.qpos = pos) && decide (D.qtok = tok)

/-! ## Row check: all pairs (query `(a, b, i)`, key `(a', b', j ≤ i)`) for one query position `i` -/

/-- Per-position max/min over `t` of a per-vertex table given as rows `[t][k]`. -/
def colMax (rows : List (List ℤ)) : List ℤ := match rows with
  | [] => [] | r :: rs => rs.foldl (List.zipWith max) r
def colMin (rows : List (List ℤ)) : List ℤ := match rows with
  | [] => [] | r :: rs => rs.foldl (List.zipWith min) r

/-- Entries of a per-position list over `V(j)`: positions `k ≤ j`, `k ≠ j − 1` (none at `j = 0`). -/
def vsel (j : ℕ) (l : List ℤ) : List ℤ := if j = 0 then [] else (l.take (j + 1)).eraseIdx (j - 1)

/-- Statement cell index of a pair. -/
def cellIdx (a b i a' b' j : ℕ) : ℕ :=
  let l30 := fun (x y z : ℕ) => D.l1.lam ⟨x % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨z % 63, Nat.mod_lt _ (by norm_num)⟩
  let bi := bkt (lamP (l30 a b i))
  let bj := if j = 0 then 0 else bkt (lamP (l30 a' b' j))
  (bi * 5 + bj) * 2 + (if 1 ≤ j ∧ a' = b then 1 else 0)

def dhatAt (i j n : ℕ) : ℤ := ((D.dhat.getD i []).getD j []).getD n (-1)

/-- Pair bound `[lo, hi]` (scale `P`) of `s_net − S_M` (mirror of `l2b_cert.row_bounds`). Arguments: query hints `hq`, its base vertex
`bq = v(a, i−1)`, key hints `hk`, its base vertex `bk = v(a', j−1)`, leak bounds, and the row/query/key summaries. -/
structure QS where      -- per (query atom, key position j)
  tkh : ℤ
  tkl : ℤ
  gkh : ℤ
  gkl : ℤ
  m3h : ℤ
  m3l : ℤ
structure KS where      -- per key atom, for query row i
  tqh : ℤ
  tql : ℤ
  g2h : ℤ
  g2l : ℤ
  m1h : ℤ
  m1l : ℤ
  m2h : ℤ
  m2l : ℤ

def pairIv (j : ℕ) (hq : AH) (bq : VH) (lq : ℤ) (hk : AH) (bk : VH) (lk : ℤ) (Lq Lk : ℤ) (qs : QS) (ks : KS) : Iv :=
  let STR := bdot hq.qm hk.kv
  let N0 := bdot hq.wk hk.pkR
  let M0 := bdot hq.pkF hk.wq
  let Gkk := bdot hq.aq hk.ak
  let tkb := bdot hq.wk bk.pvR
  let gkvb := bdot hq.aq bk.akv
  let gbb := bdot bq.aqv bk.akv
  let tqb := bdot bq.pvF hk.wq
  let g2b := bdot bq.aqv hk.ak
  let isk := recip hk.slo hk.shi
  let isq := recip hq.slo hq.shi
  let rsk := recip Lk hk.sup
  let rsq := recip Lq hq.sup
  let ck : Iv := ⟨rsk.lo - isk.hi, rsk.hi - isk.lo⟩
  let cq : Iv := ⟨rsq.lo - isq.hi, rsq.hi - isq.lo⟩
  -- K term
  let dKh := if j = 0 then 0 else max 0 (qs.tkh - tkb.lo)
  let dKl := if j = 0 then 0 else min 0 (qs.tkl - tkb.hi)
  let r1 := ratio (N0.lo + fdivP P (lk * dKl)) (N0.hi + cdivP P (lk * dKh)) Lk hk.sup
  let f0 := Iv.mul P N0 isk
  -- Q term
  let dQh := max 0 (ks.tqh - tqb.lo)
  let dQl := min 0 (ks.tql - tqb.hi)
  let r2 := ratio (M0.lo + fdivP P (lq * dQl)) (M0.hi + cdivP P (lq * dQh)) Lq hq.sup
  let g0 := Iv.mul P M0 isq
  -- X term
  let Th := if j = 0 then 0 else max 0 (ks.m1h + ks.m2h + qs.m3h + gbb.hi)
  let Tl := if j = 0 then 0 else min 0 (ks.m1l + ks.m2l + qs.m3l + gbb.lo)
  let ll := cdivP P (lq * lk)
  let T1 := Iv.mul P ⟨fdivP P (Tl * ll), cdivP P (Th * ll)⟩ (Iv.mul P rsq rsk)
  let t2h := max 0 (ks.g2h - g2b.lo)
  let t2l := min 0 (ks.g2l - g2b.hi)
  let T2 := Iv.mul P (Iv.mul P ⟨fdivP P (lq * t2l), cdivP P (lq * t2h)⟩ rsq) ck
  let t3h := if j = 0 then 0 else max 0 (qs.gkh - gkvb.lo)
  let t3l := if j = 0 then 0 else min 0 (qs.gkl - gkvb.hi)
  let T3 := Iv.mul P (Iv.mul P ⟨fdivP P (lk * t3l), cdivP P (lk * t3h)⟩ rsk) cq
  let T4 := Iv.mul P (Iv.mul P cq ck) Gkk
  ⟨STR.lo + (r1.lo - f0.hi) + (r2.lo - g0.hi) + T1.lo + T2.lo + T3.lo + T4.lo,
   STR.hi + (r1.hi - f0.lo) + (r2.hi - g0.lo) + T1.hi + T2.hi + T3.hi + T4.hi⟩

/-- Keys at position `j`: `(a', b')` with hints (`j = 0`: only `(t, t)`). -/
def keysAt (j : ℕ) : List (ℕ × ℕ) := if j = 0 then (List.range 8).map fun t => (t, t) else (List.range 64).map fun n => (n / 8, n % 8)

/-! ### Summary hints -/

def vtab (f : VH → ℤ) : List (List ℤ) := (List.range 8).map fun t => (List.range 63).map fun k => f (D.vget t k)

/-- `p ↦ max over V(p)` and `p ↦ min over V(p)` of a per-position list. -/
def redH (l : List ℤ) : List ℤ := (List.range 63).map fun p => lmaxNE (vsel p l)
def redL (l : List ℤ) : List ℤ := (List.range 63).map fun p => lminNE (vsel p l)

def asOf (j a b : ℕ) : AS :=
  let h := D.aget j a b
  ⟨redH (colMax (D.vtab fun w => (bdot h.wk w.pvR).hi)), redL (colMin (D.vtab fun w => (bdot h.wk w.pvR).lo)),
   redH (colMax (D.vtab fun w => (bdot h.aq w.akv).hi)), redL (colMin (D.vtab fun w => (bdot h.aq w.akv).lo)),
   redH (colMax (D.vtab fun w => (bdot w.pvF h.wq).hi)), redL (colMin (D.vtab fun w => (bdot w.pvF h.wq).lo)),
   redH (colMax (D.vtab fun w => (bdot w.aqv h.ak).hi)), redL (colMin (D.vtab fun w => (bdot w.aqv h.ak).lo))⟩

def asget (j a b : ℕ) : AS := (D.as_.getD j []).getD (a * 8 + b) ⟨[], [], [], [], [], [], [], []⟩
def chkAS (j a b : ℕ) : Bool := decide (D.asget j a b = D.asOf j a b)

def vsOf (t k : ℕ) : VS :=
  let w := D.vget t k
  ⟨redH (colMax (D.vtab fun v => (bdot v.aqv w.akv).hi)), redL (colMin (D.vtab fun v => (bdot v.aqv w.akv).lo)),
   redH (colMax (D.vtab fun v => (bdot w.aqv v.akv).hi)), redL (colMin (D.vtab fun v => (bdot w.aqv v.akv).lo))⟩

def vsget (t k : ℕ) : VS := (D.vs.getD t []).getD k ⟨[], [], [], []⟩
def chkVS (t k : ℕ) : Bool := decide (D.vsget t k = D.vsOf t k)

/-- Row hints from the vertex hints: `m1H[k] = max_t max_{v ∈ V(i)} Gvv(v, (t,k)).hi`. -/
def rsOf (i : ℕ) : RS :=
  ⟨redH (colMax ((List.range 8).map fun t => (List.range 63).map fun k => ((D.vsget t k).cH).getD i 0)),
   redL (colMin ((List.range 8).map fun t => (List.range 63).map fun k => ((D.vsget t k).cL).getD i 0))⟩

def rsget (i : ℕ) : RS := D.rs.getD i ⟨[], []⟩
def chkRS (i : ℕ) : Bool := decide (D.rsget i = D.rsOf i)

/-! ### Pair checks -/

/-- Pair interval of query atom `(a, b, i)` and key atom `(a', b', j)` from the hints. -/
def pairAt (i a b j a' b' : ℕ) : Iv :=
  let hq := D.aget i a b; let bq := D.vget a (i - 1); let sq := D.asget i a b; let vq := D.vsget a (i - 1)
  let ri := D.rsget i
  let qs : QS := ⟨sq.tkH.getD j 0, sq.tkL.getD j 0, sq.gkH.getD j 0, sq.gkL.getD j 0, -(vq.rL.getD j 0), -(vq.rH.getD j 0)⟩
  let hk := D.aget j a' b'; let bk := D.vget a' (j - 1); let sk := D.asget j a' b'; let vk := D.vsget a' (j - 1)
  let ks : KS := ⟨sk.tqH.getD i 0, sk.tqL.getD i 0, sk.g2H.getD i 0, sk.g2L.getD i 0, ri.m1H.getD j 0, ri.m1L.getD j 0,
    -(vk.cL.getD i 0), -(vk.cH.getD i 0)⟩
  pairIv j hq bq hq.lm hk bk hk.lm hq.llo hk.llo qs ks

/-- All pair checks of query atom `(a, b, i)` against keys at positions `j ∈ [j0, j1)`, `j ≤ i`. -/
def chkQ (i a b j0 j1 : ℕ) : Bool :=
  ((List.range (min j1 (i + 1))).drop j0).all fun j =>
    (keysAt j).all fun (a', b') =>
      let I := D.pairAt i a b j a' b'
      let m : ℕ := if 1 ≤ j ∧ a' = b then 1 else 0
      decide (max (-I.lo) I.hi ≤ 64 * D.dhatAt i j (((D.aget i a b).bk * 5 + (if j = 0 then 0 else (D.aget j a' b').bk)) * 2 + m))

end L2Data

end FiveAxioms.X.L2B
