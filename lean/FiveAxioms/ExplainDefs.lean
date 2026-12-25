import FiveAxioms.Defs

/-! # Locking-In definitions: exact rational exp enclosures (L2). Kernel-evaluable (ℚ arithmetic, structural recursion). -/

open Finset

namespace FiveAxioms.X

/-- Taylor polynomial `∑_{m<n} r^m / m!`, by structural recursion (kernel-friendly). -/
def taylor (r : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => taylor r n + r ^ n / (n.factorial : ℚ)

/-- Mathlib's remainder bound for `|r| ≤ 1`: `|r|^n · (n+1)/(n!·n)`. -/
def expErr (r : ℚ) (n : ℕ) : ℚ := |r| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * n))

/-- Lower enclosure of `exp q` with argument reduction `exp q = exp (q/2^k)^(2^k)`. -/
def expLo (q : ℚ) (k n : ℕ) : ℚ :=
  let r := q / 2 ^ k
  let lo := taylor r n - expErr r n
  if lo ≤ 0 then 0 else lo ^ (2 ^ k)

/-- Upper enclosure of `exp q`. -/
def expHi (q : ℚ) (k n : ℕ) : ℚ :=
  let r := q / 2 ^ k
  (taylor r n + expErr r n) ^ (2 ^ k)

/-- Attention-weighted average of one-hot tokens: `v y = ∑_j a_j [x_j = y]`. -/
noncomputable def attnAvg {K n : ℕ} (x : Fin n → Fin K) (a : Fin n → ℝ) : Fin K → ℝ :=
  fun y => ∑ j, a j * if x j = y then 1 else 0

/-- Bayes predictive for current state `s` after `N` in-context transitions, all `s → y0`:
`p*(y) = (N·[y = y0] + α Q(s,y)) / (N + α)`; `Q` is the row `Q(s, ·)`. -/
noncomputable def bayesRow {K : ℕ} (α : ℝ) (Q : Fin K → ℝ) (y0 : Fin K) (N : ℕ) : Fin K → ℝ :=
  fun y => ((if y = y0 then (N : ℝ) else 0) + α * Q y) / (N + α)

/-! ## L1 `Net.spec`: exact semantics of the 2-layer, 1-head, no-LayerNorm ExplainNet (row-vector convention, explain/EXPLAIN_PREREG.md §1). -/

/-- Exported weights (exact rationals; the dyadic export of the checkpoint). Layers are indexed by `Fin 2`. -/
structure Weights (K T d : ℕ) where
  E : Fin K → Fin d → ℚ
  P : Fin T → Fin d → ℚ
  U : Fin d → Fin K → ℚ
  Wq : Fin 2 → Fin d → Fin d → ℚ
  Wk : Fin 2 → Fin d → Fin d → ℚ
  Wv : Fin 2 → Fin d → Fin d → ℚ
  Wo : Fin 2 → Fin d → Fin d → ℚ

variable {K T d : ℕ}

/-- Row vector times matrix. -/
noncomputable def vm (v : Fin d → ℝ) (M : Fin d → Fin d → ℚ) : Fin d → ℝ := fun b => ∑ a, v a * (M a b : ℝ)

/-- Residual stream after embedding. -/
noncomputable def h0 (θ : Weights K T d) (c : Fin T → Fin K) (i : Fin T) : Fin d → ℝ := fun a => (θ.E (c i) a : ℝ) + (θ.P i a : ℝ)

/-- Attention score of layer `l` between residual vectors. -/
noncomputable def score (θ : Weights K T d) (l : Fin 2) (u w : Fin d → ℝ) : ℝ :=
  (∑ b, vm u (θ.Wq l) b * vm w (θ.Wk l) b) / Real.sqrt d

/-- Causal softmax weights over `j ≤ i`. -/
noncomputable def attn (θ : Weights K T d) (l : Fin 2) (h : Fin T → Fin d → ℝ) (i j : Fin T) : ℝ :=
  if j ≤ i then Real.exp (score θ l (h i) (h j)) / ∑ j' ∈ Finset.univ.filter (· ≤ i), Real.exp (score θ l (h i) (h j')) else 0

/-- One attention layer with residual connection. -/
noncomputable def layer (θ : Weights K T d) (l : Fin 2) (h : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun i b => h i b + ∑ j, attn θ l h i j * vm (vm (h j) (θ.Wv l)) (θ.Wo l) b

/-- Exact real logits of the network at position `i`. -/
noncomputable def logits (θ : Weights K T d) (c : Fin T → Fin K) (i : Fin T) : Fin K → ℝ :=
  fun y => ∑ a, layer θ 1 (layer θ 0 (h0 θ c)) i a * (θ.U a y : ℝ)

/-! ## LayerNorm (A3 Branch B). `ln0` is LN without its affine part; the network applies `γ ⊙ ln0 + b`. -/

/-- Euclidean norm of a vector. -/
noncomputable def nrm {n : ℕ} (f : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)

noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

noncomputable def cent {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => x i - mean x

/-- `√(var x + eps)`. -/
noncomputable def sig {n : ℕ} (eps : ℝ) (x : Fin n → ℝ) : ℝ := Real.sqrt (nrm (cent x) ^ 2 / n + eps)

noncomputable def ln0 {n : ℕ} (eps : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => cent x i / sig eps x

/-- Mean squared Hellinger distance between two families of distributions over contexts `ι` (the paper's `S`). -/
noncomputable def hS {ι κ : Type*} [Fintype ι] [Fintype κ] (P Q : ι → κ → ℝ) : ℝ :=
  (∑ c, ∑ y, (Real.sqrt (P c y) - Real.sqrt (Q c y)) ^ 2) / (2 * Fintype.card ι)

/-! ## L4: dyadic interval arithmetic (kernel-evaluable; values are `m / 2^P` with `m : ℤ`). -/

/-- A closed interval `[lo, hi] / 2^P`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- `x ∈ I` at precision `P`. -/
def Iv.mem (P : ℕ) (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) / 2 ^ P ≤ x ∧ x ≤ (I.hi : ℝ) / 2 ^ P

def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

/-- Floor and ceiling division by `2^P`. -/
def fdivP (P : ℕ) (m : ℤ) : ℤ := m / (2 ^ P : ℤ)
def cdivP (P : ℕ) (m : ℤ) : ℤ := -((-m) / (2 ^ P : ℤ))

/-- Product with outward rounding back to precision `P`. -/
def Iv.mul (P : ℕ) (I J : Iv) : Iv :=
  let a := I.lo * J.lo; let b := I.lo * J.hi; let c := I.hi * J.lo; let d := I.hi * J.hi
  ⟨fdivP P (min (min a b) (min c d)), cdivP P (max (max a b) (max c d))⟩

/-- Dot product of two interval lists (structural recursion). -/
def Iv.dot (P : ℕ) : List Iv → List Iv → Iv
  | I :: Is, J :: Js => Iv.add (Iv.mul P I J) (Iv.dot P Is Js)
  | _, _ => ⟨0, 0⟩

/-! ## A8: layer 1 of a LayerNorm attention model (`attn_only.Transformer`, block 0) and its leak certificate -/

/-- Layer-1 weights: token/position embeddings, LN1 affine, query and key maps (row-vector convention). -/
structure L1W (K T d : ℕ) where
  E : Fin K → Fin d → ℚ
  P : Fin T → Fin d → ℚ
  g : Fin d → ℚ
  b : Fin d → ℚ
  Wq : Fin d → Fin d → ℚ
  Wk : Fin d → Fin d → ℚ

/-- LayerNorm epsilon, as the real number `1/100000`. -/
noncomputable def lnEps : ℝ := 1 / 100000

variable {K T d : ℕ}

/-- LN1 output for token `t` at position `k`. -/
noncomputable def L1W.u (θ : L1W K T d) (t : Fin K) (k : Fin T) : Fin d → ℝ :=
  fun e => (θ.g e : ℝ) * ln0 lnEps (fun f => (θ.E t f : ℝ) + θ.P k f) e + θ.b e

/-- Layer-1 attention score of query (token `b`, position `i`) on key (token `t`, position `k`). -/
noncomputable def L1W.score (θ : L1W K T d) (b : Fin K) (i : Fin T) (t : Fin K) (k : Fin T) : ℝ :=
  (∑ f, vm (θ.u b i) θ.Wq f * vm (θ.u t k) θ.Wk f) / Real.sqrt d

/-- Exact real causal layer-1 attention of context `c`. -/
noncomputable def L1W.attn (θ : L1W K T d) (c : Fin T → Fin K) (i j : Fin T) : ℝ :=
  if j ≤ i then Real.exp (θ.score (c i) i (c j) j) /
    ∑ j' ∈ Finset.univ.filter (· ≤ i), Real.exp (θ.score (c i) i (c j') j') else 0

/-- Integer data of a layer-1 certificate. Embeddings `eI`, `pI` share scale `2^sx`; other weights have their own scales.
Hints (all re-checked): `xs` (row sums), `rlo` (1/√ enclosures), `qC`/`kC` (weight columns as intervals), `ul`/`ql`/`kl` (LN output, query
and key interval vectors at precision `prec`), `Uh`/`Lh` (score bounds at scale `2^prec · sd`), `lam` (leak bounds at scale `2^30`). -/
structure L1Data (K T d : ℕ) where
  sd : ℕ
  prec : ℕ
  sx : ℕ
  sg : ℕ
  sb : ℕ
  sq : ℕ
  sk : ℕ
  eI : Fin K → Fin d → ℤ
  pI : Fin T → Fin d → ℤ
  gI : Fin d → ℤ
  bI : Fin d → ℤ
  qI : Fin d → Fin d → ℤ
  kI : Fin d → Fin d → ℤ
  xs : Fin K → Fin T → ℤ
  rlo : Fin K → Fin T → ℤ
  qC : Fin d → List Iv
  kC : Fin d → List Iv
  ul : Fin K → Fin T → List Iv
  ql : Fin K → Fin T → List Iv
  kl : Fin K → Fin T → List Iv
  Uh : Fin K → Fin T → Fin T → ℤ
  Lh : Fin K → Fin K → Fin T → ℤ
  lam : Fin K → Fin K → Fin T → ℤ

/-- The weights the data denotes. -/
def L1Data.θ (D : L1Data K T d) : L1W K T d where
  E t f := (D.eI t f : ℚ) / 2 ^ D.sx
  P k f := (D.pI k f : ℚ) / 2 ^ D.sx
  g e := (D.gI e : ℚ) / 2 ^ D.sg
  b e := (D.bI e : ℚ) / 2 ^ D.sb
  Wq a f := (D.qI a f : ℚ) / 2 ^ D.sq
  Wk a f := (D.kI a f : ℚ) / 2 ^ D.sk

/-- Outward-rounded interval (precision `P`) of `n / den`, `den > 0`. -/
def ivQ (P : ℕ) (n : ℤ) (den : ℤ) : Iv := ⟨n * 2 ^ P / den, -((-(n * 2 ^ P)) / den)⟩

/-- Centred LN input, scaled: `Y_e = d·X_e − ∑X` with `X = eI + pI` (so `cent x e = Y_e / (d·2^sx)` once `xs` is checked). -/
def L1Data.Y (D : L1Data K T d) (t : Fin K) (k : Fin T) (e : Fin d) : ℤ :=
  (d : ℤ) * (D.eI t e + D.pI k e) - D.xs t k

def L1Data.vnum (D : L1Data K T d) (t : Fin K) (k : Fin T) : ℤ :=
  100000 * (List.ofFn fun e => D.Y t k e * D.Y t k e).sum + (d : ℤ) ^ 3 * 2 ^ (2 * D.sx)

def L1Data.vden (D : L1Data K T d) : ℤ := 100000 * (d : ℤ) ^ 3 * 2 ^ (2 * D.sx)

/-- The interval the checker computes for the LN1 output coordinate `e`. -/
def L1Data.uIv (D : L1Data K T d) (t : Fin K) (k : Fin T) (e : Fin d) : Iv :=
  Iv.add (Iv.mul D.prec (Iv.mul D.prec (ivQ D.prec (D.gI e) (2 ^ D.sg)) (ivQ D.prec (D.Y t k e) ((d : ℤ) * 2 ^ D.sx)))
    ⟨D.rlo t k, D.rlo t k + 1⟩) (ivQ D.prec (D.bI e) (2 ^ D.sb))

def L1Data.qCol (D : L1Data K T d) (f : Fin d) : List Iv := List.ofFn fun a => ivQ D.prec (D.qI a f) (2 ^ D.sq)
def L1Data.kCol (D : L1Data K T d) (f : Fin d) : List Iv := List.ofFn fun a => ivQ D.prec (D.kI a f) (2 ^ D.sk)

/-- Column hints (checked once). -/
def L1Data.chkCols (D : L1Data K T d) : Bool :=
  (List.finRange d).all fun f => decide (D.qC f = D.qCol f) && decide (D.kC f = D.kCol f)

/-- Checks for the vectors of (token `t`, position `k`): row sum, the 1/√ enclosure, and the three interval-vector hints. -/
def L1Data.chkVec (D : L1Data K T d) (t : Fin K) (k : Fin T) : Bool :=
  decide (D.xs t k = (List.ofFn fun f => D.eI t f + D.pI k f).sum) &&
  decide (0 ≤ D.rlo t k) &&
  decide (D.rlo t k ^ 2 * D.vnum t k ≤ 2 ^ (2 * D.prec) * D.vden) &&
  decide (2 ^ (2 * D.prec) * D.vden ≤ (D.rlo t k + 1) ^ 2 * D.vnum t k) &&
  decide (D.ul t k = List.ofFn (D.uIv t k)) &&
  decide (D.ql t k = List.ofFn fun f => Iv.dot D.prec (D.ul t k) (D.qC f)) &&
  decide (D.kl t k = List.ofFn fun f => Iv.dot D.prec (D.ul t k) (D.kC f))

/-- Score interval (dot product at precision `prec`; the real score is this over `2^prec · sd`). -/
def L1Data.sIv (D : L1Data K T d) (b : Fin K) (i : Fin T) (t : Fin K) (k : Fin T) : Iv :=
  Iv.dot D.prec (D.ql b i) (D.kl t k)

/-- Integer bound `⌈2^30 / T₈(y)⌉` for `y = Y / Dn ≥ 0` (so that `exp(−y) ≤ termInt / 2^30`). -/
def termInt (Dn Y : ℤ) : ℤ :=
  let num := 40320 * Dn ^ 8 * 2 ^ 30
  let den := 40320 * Dn ^ 8 + 40320 * Y * Dn ^ 7 + 20160 * Y ^ 2 * Dn ^ 6 + 6720 * Y ^ 3 * Dn ^ 5 + 1680 * Y ^ 4 * Dn ^ 4 +
    336 * Y ^ 5 * Dn ^ 3 + 56 * Y ^ 6 * Dn ^ 2 + 8 * Y ^ 7 * Dn + Y ^ 8
  Int.neg ((-num) / den)

/-- Key positions other than `i − 1` that query position `i` sees: all `k < i − 1`, and `i` itself. -/
def others (i : Fin T) : List (Fin T) := (List.finRange T).filter (fun k => k.val + 1 < i.val || k = i)

/-- Checks for query token `b` at position `i ≥ 1`. -/
def L1Data.chkQuery (D : L1Data K T d) (b : Fin K) (i : Fin T) : Bool :=
  (others i).all (fun k => if k = i then decide ((D.sIv b i b i).hi ≤ D.Uh b i k)
    else (List.finRange K).all fun t => decide ((D.sIv b i t k).hi ≤ D.Uh b i k)) &&
  (List.finRange K).all fun a =>
    (List.finRange T).all fun j => if j.val + 1 = i.val then
      decide (D.Lh a b i ≤ (D.sIv b i a j).lo) &&
      (decide (2 ^ 30 ≤ D.lam a b i) ||
        ((others i).all (fun k => decide (D.Uh b i k ≤ D.Lh a b i)) &&
          let S := ((others i).map fun k => termInt (2 ^ D.prec * D.sd) (D.Lh a b i - D.Uh b i k)).sum
          decide (2 ^ 30 * S ≤ D.lam a b i * (2 ^ 30 + S))))
    else true

end FiveAxioms.X
