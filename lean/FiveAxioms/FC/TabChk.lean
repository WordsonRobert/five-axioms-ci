import FiveAxioms.FCDefs
import Mathlib.Data.List.Zip

/-! # FC6: packed-integer table checkers (kernel side) and their soundness

Data is stored as packed `Nat` literals: little-endian slots of `WB` bits, each holding `v + OFF`. This keeps per-module memory
low (`explain/FC6_DESIGN.md` §7). A table row is checked by exact integer arithmetic. `chk_sound` turns `chk … = true` into
per-entry integer inequalities, which the semantic layer then scales to reals. -/

namespace FiveAxioms.FC.Tab

/-- `k` slots of `WB` bits, offset `OFF`. -/
def unpk (WB : ℕ) (OFF : ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, n => (((n % 2 ^ WB : ℕ) : ℤ) - OFF) :: unpk WB OFF k (n / 2 ^ WB)

def lsum (l : List ℤ) : ℤ := l.foldl (· + ·) 0
def dotL (a b : List ℤ) : ℤ := lsum (List.zipWith (· * ·) a b)

/-- `64·cent v` as integers (no division). -/
def cent64 (v : List ℤ) : List ℤ := let s := lsum v; v.map (fun x => 64 * x - s)

/-- One row: for every column `k`, `|p_k · A − (cent64 v) · col_k · B| ≤ RADN`. -/
def chkRow (A B RADN : ℤ) (cols : List (List ℤ)) (v p : List ℤ) : Bool :=
  (cols.zip p).all fun (col, pv) => decide (|pv * A - dotL (cent64 v) col * B| ≤ RADN)

theorem unpk_length (WB : ℕ) (OFF : ℤ) (k n : ℕ) : (unpk WB OFF k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [unpk, ih]

theorem chkRow_sound (A B RADN : ℤ) (cols : List (List ℤ)) (v p : List ℤ)
    (h : chkRow A B RADN cols v p = true) (k : ℕ) (hc : k < cols.length) (hp : k < p.length) :
    |p[k] * A - dotL (cent64 v) cols[k] * B| ≤ RADN := by
  unfold chkRow at h
  rw [List.all_eq_true] at h
  have hz : k < (cols.zip p).length := by simp [List.length_zip]; omega
  have hm : (cols.zip p)[k] ∈ cols.zip p := List.getElem_mem hz
  have := h _ hm
  simp only [decide_eq_true_eq] at this
  have e : (cols.zip p)[k] = (cols[k], p[k]) := List.getElem_zip
  rw [e] at this; exact this

/-- `M c` for a row-list matrix (`(M c)_a = ∑_b M_ab c_b`). -/
def matvecL (M : List (List ℤ)) (c : List ℤ) : List ℤ := M.map (fun row => dotL row c)
/-- entrywise product. -/
def hadL (g c : List ℤ) : List ℤ := List.zipWith (· * ·) g c
/-- column `t` of `8·U − ∑_y U` (logits centred over the K = 8 outputs), `U` given by rows `e`. -/
def ucol (U : List (List ℤ)) (t : ℕ) : List ℤ := U.map (fun row => 8 * row.getD t 0 - lsum row)

/-- H-type chunk: atoms `(x, j)` with input vector `vec x j`, stored packed rows `P`. -/
def chkAtoms (A B RADN : ℤ) (cols : List (List ℤ)) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ) (np : ℕ)
    (xs : List (ℕ × ℕ)) (P : List ℕ) : Bool :=
  xs.length == P.length && (xs.zip P).all fun (xj, p) => chkRow A B RADN cols (vec xj.1 xj.2) (unpk WB OFF np p)

theorem chkAtoms_sound (A B RADN : ℤ) (cols : List (List ℤ)) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ) (np : ℕ)
    (xs : List (ℕ × ℕ)) (P : List ℕ) (h : chkAtoms A B RADN cols vec WB OFF np xs P = true) (t : ℕ) (ht : t < xs.length) :
    ∃ ht' : t < P.length, chkRow A B RADN cols (vec xs[t].1 xs[t].2) (unpk WB OFF np P[t]) = true := by
  unfold chkAtoms at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have ht' : t < P.length := h.1 ▸ ht
  refine ⟨ht', ?_⟩
  have hz : t < (xs.zip P).length := by simp [List.length_zip]; omega
  have := h.2 _ (List.getElem_mem hz)
  have e : (xs.zip P)[t] = (xs[t], P[t]) := List.getElem_zip
  rw [e] at this; exact this

/-- Chunk of a global atom list `xs` and data list `P`: entries `a … a+m−1`. -/
theorem chkAtoms_slice (A B RADN : ℤ) (cols : List (List ℤ)) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ) (np : ℕ)
    (xs : List (ℕ × ℕ)) (P : List ℕ) (a m : ℕ)
    (h : chkAtoms A B RADN cols vec WB OFF np ((xs.drop a).take m) ((P.drop a).take m) = true)
    (n : ℕ) (hn1 : a ≤ n) (hn2 : n < a + m) (hx : n < xs.length) :
    ∃ hp : n < P.length, chkRow A B RADN cols (vec xs[n].1 xs[n].2) (unpk WB OFF np P[n]) = true := by
  have ht : n - a < ((xs.drop a).take m).length := by simp [List.length_take, List.length_drop]; omega
  obtain ⟨hp', hr⟩ := chkAtoms_sound A B RADN cols vec WB OFF np _ _ h (n - a) ht
  have hP : n < P.length := by simp [List.length_take, List.length_drop] at hp'; omega
  refine ⟨hP, ?_⟩
  simp only [List.getElem_take, List.getElem_drop] at hr
  have e : a + (n - a) = n := by omega
  simp only [e] at hr; exact hr

/-- Assemble chunk theorems `∀ c < C, chunk (c·m) m` into every entry. -/
theorem chkAtoms_all (A B RADN : ℤ) (cols : List (List ℤ)) (vec : ℕ → ℕ → List ℤ) (WB : ℕ) (OFF : ℤ) (np : ℕ)
    (xs : List (ℕ × ℕ)) (P : List ℕ) (m C : ℕ) (hC : xs.length ≤ C * m)
    (h : ∀ c < C, chkAtoms A B RADN cols vec WB OFF np ((xs.drop (c * m)).take m) ((P.drop (c * m)).take m) = true)
    (n : ℕ) (hx : n < xs.length) :
    ∃ hp : n < P.length, chkRow A B RADN cols (vec xs[n].1 xs[n].2) (unpk WB OFF np P[n]) = true := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [Nat.mul_zero] at hC; omega
    · exact h0
  have hc : n / m < C := by
    rw [Nat.div_lt_iff_lt_mul hm]; omega
  exact chkAtoms_slice A B RADN cols vec WB OFF np xs P _ m (h _ hc) n (Nat.div_mul_le_self n m)
    (by have := Nat.lt_div_mul_add (a := n) hm; omega) hx

/-- A chunk: rows `a … a+n−1` of the stored data each pass `chkRow`. -/
def chkRange (WB : ℕ) (OFF A B RADN : ℤ) (cols : List (List ℤ)) (V P : List ℕ) (nv np : ℕ) (a n : ℕ) : Bool :=
  (((V.drop a).take n).zip ((P.drop a).take n)).all fun (v, p) => chkRow A B RADN cols (unpk WB OFF nv v) (unpk WB OFF np p)

theorem chkRange_sound (WB : ℕ) (OFF A B RADN : ℤ) (cols : List (List ℤ)) (V P : List ℕ) (nv np a n : ℕ)
    (h : chkRange WB OFF A B RADN cols V P nv np a n = true) (t : ℕ) (ht : t < n) (hV : a + t < V.length) (hP : a + t < P.length) :
    chkRow A B RADN cols (unpk WB OFF nv V[a + t]) (unpk WB OFF np P[a + t]) = true := by
  unfold chkRange at h
  rw [List.all_eq_true] at h
  have hz : t < (((V.drop a).take n).zip ((P.drop a).take n)).length := by
    simp [List.length_zip, List.length_take, List.length_drop]; omega
  have := h _ (List.getElem_mem hz)
  simpa [List.getElem_zip, List.getElem_take, List.getElem_drop] using this

theorem foldl_add_eq (l : List ℤ) (a : ℤ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [List.foldl, ih]; ring

theorem lsum_eq (l : List ℤ) : lsum l = l.sum := by simp [lsum, foldl_add_eq]

/-- `lsum` of a length-`n` list as a `Fin n` sum. -/
theorem lsum_fin (l : List ℤ) {n : ℕ} (hl : l.length = n) : lsum l = ∑ i : Fin n, l[i.val]'(by omega) := by
  subst hl; rw [lsum_eq, ← List.sum_ofFn]; congr 1; exact (List.ofFn_getElem).symm

theorem dotL_fin (a b : List ℤ) {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    dotL a b = ∑ i : Fin n, a[i.val]'(by omega) * b[i.val]'(by omega) := by
  unfold dotL
  rw [lsum_fin _ (n := n) (by simp [List.length_zipWith, ha, hb])]
  exact Finset.sum_congr rfl fun i _ => by simp [List.getElem_zipWith]

theorem cent64_length (v : List ℤ) : (cent64 v).length = v.length := by simp [cent64]

theorem cent64_get (v : List ℤ) (i : ℕ) (h : i < (cent64 v).length) :
    (cent64 v)[i] = 64 * v[i]'(by simpa [cent64_length] using h) - lsum v := by
  simp [cent64]

/-- Real meaning of a row check: with `v/2^SE` the input vector and `col/2^SA` the frame column (length 64),
`dotL (cent64 v) col / (64·2^SE·2^SA) = ∑_e (v_e/2^SE − mean) · col_e/2^SA`. -/
theorem dot_cent_real (v col : List ℤ) (hv : v.length = 64) (hc : col.length = 64) (SE SA : ℕ) :
    ((dotL (cent64 v) col : ℤ) : ℝ) / (64 * 2 ^ SE * 2 ^ SA) =
      ∑ e : Fin 64, ((v[e.val]'(by omega) : ℝ) / 2 ^ SE - (∑ f : Fin 64, (v[f.val]'(by omega) : ℝ) / 2 ^ SE) / 64) *
        ((col[e.val]'(by omega) : ℝ) / 2 ^ SA) := by
  rw [dotL_fin _ _ (n := 64) (by rw [cent64_length, hv]) hc]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cent64_get, lsum_fin v hv]
  push_cast
  rw [← Finset.sum_div]
  field_simp

/-- **Row check, real form.** With `A = 64·2^SE·2^SA` and `B = 2^SB`, a passing row gives, for every column `k`,
`|p_k/2^SB − ∑_e cent(v/2^SE)_e · col_ke/2^SA| ≤ RADN / (A·B)`. -/
theorem chkRow_real (SE SA SB : ℕ) (RADN : ℤ) (cols : List (List ℤ)) (v p : List ℤ)
    (h : chkRow (64 * 2 ^ SE * 2 ^ SA) (2 ^ SB) RADN cols v p = true) (hv : v.length = 64)
    (k : ℕ) (hc : k < cols.length) (hp : k < p.length) (hck : cols[k].length = 64) :
    |(p[k] : ℝ) / 2 ^ SB - ∑ e : Fin 64, ((v[e.val]'(by omega) : ℝ) / 2 ^ SE - (∑ f : Fin 64, (v[f.val]'(by omega) : ℝ) / 2 ^ SE) / 64) *
        ((cols[k][e.val]'(by omega) : ℝ) / 2 ^ SA)| ≤ (RADN : ℝ) / ((64 * 2 ^ SE * 2 ^ SA) * 2 ^ SB) := by
  have hi := chkRow_sound _ _ RADN cols v p h k hc hp
  rw [← dot_cent_real v cols[k] hv hck SE SA]
  have hA : (0 : ℝ) < 64 * 2 ^ SE * 2 ^ SA := by positivity
  have hB : (0 : ℝ) < 2 ^ SB := by positivity
  have hiR : |((p[k] * (64 * 2 ^ SE * 2 ^ SA) - dotL (cent64 v) cols[k] * 2 ^ SB : ℤ) : ℝ)| ≤ (RADN : ℝ) := by exact_mod_cast hi
  push_cast at hiR
  have e : (p[k] : ℝ) / 2 ^ SB - (dotL (cent64 v) cols[k] : ℝ) / (64 * 2 ^ SE * 2 ^ SA) =
      ((p[k] : ℝ) * (64 * 2 ^ SE * 2 ^ SA) - (dotL (cent64 v) cols[k] : ℝ) * 2 ^ SB) / ((64 * 2 ^ SE * 2 ^ SA) * 2 ^ SB) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 64 * 2 ^ SE * 2 ^ SA * 2 ^ SB by positivity)]
  exact div_le_div_of_nonneg_right hiR (by positivity)

end FiveAxioms.FC.Tab
