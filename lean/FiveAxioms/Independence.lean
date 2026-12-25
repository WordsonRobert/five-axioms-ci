import FiveAxioms.Objective

/-! # Lemma T6.2: each axiom fails in a model where the other three hold (A2 as decided 2026-12-22, A3 accumulated-gain law of round 3) -/

open Finset Real

namespace FiveAxioms.CounterModel

/-- Run on two tokens, one context, one document, features indexed by `ℕ`: feature `k` enters at
saddle `k` and grows (gain `g`) only during plateau `k`. Every knob is exposed. -/
noncomputable def run (net : ℝ) (W : Params (Fin 2) Unit) (g s : ℝ) :
    Run (Fin 2) Unit Unit Unit Unit ℕ where
  net _ _ _ := net
  W _ := W
  stage _ := 0
  Φ _ _ := 0
  onPlateau _ := True
  gainAt j f := if f = j then g else 0
  next k := k
  esc k := k
  escDel _ k := k + s
  size _ := 1

abbrev HA1 (R : Run (Fin 2) Unit Unit Unit Unit ℕ) := A1FiniteDictionary R 0
abbrev HA2 (R : Run (Fin 2) Unit Unit Unit Unit ℕ) :=
  A2PlateauOptimality R (fun _ => 1) id (fun _ _ => 1 / 2) 1 0
abbrev HA3 (R : Run (Fin 2) Unit Unit Unit Unit ℕ) := A3AccumulatedGain R (exp 1) 1 0
abbrev HA4 (R : Run (Fin 2) Unit Unit Unit Unit ℕ) := A4EscapeShift R 0

theorem logits_zero_right (W : Params (Fin 2) Unit) (k) : logits W 0 k = 0 := by simp [logits]

theorem a1 (W g s) : HA1 (run 0 W g s) := ⟨fun _ _ k => by simp [run, logits_zero_right]⟩

theorem obj_eq (W : Params (Fin 2) Unit) :
    obj (fun _ : Unit => 1) (fun _ => (⟨0, fun _ => 1 / 2⟩ : Example (Fin 2) Unit)) 1 W
      = obj (fun _ : Unit => 1) (fun _ => (⟨0, fun _ => 1 / 2⟩ : Example (Fin 2) Unit)) 1 0
        + 1 / 2 * ‖W‖ ^ 2 := by
  have : ∀ V : Params (Fin 2) Unit, logits V 0 = fun _ => 0 := fun V => funext (logits_zero_right V)
  simp [obj, ce, this]

theorem zero_isMin : IsMinOn
    (obj (fun _ : Unit => 1) (fun _ => (⟨0, fun _ => 1 / 2⟩ : Example (Fin 2) Unit)) 1) Set.univ 0 :=
  fun V _ => by
    show obj _ _ 1 0 ≤ obj _ _ 1 V
    rw [obj_eq V]
    have : 0 ≤ 1 / 2 * ‖V‖ ^ 2 := by positivity
    linarith

theorem a2 (net g s) : HA2 (run net 0 g s) :=
  ⟨fun _ _ => ⟨0, zero_isMin, by simp [run]⟩⟩

theorem accGain_run (net W g s) (k f : ℕ) :
    accGain (run net W g s) (k + 1) f = if f ≤ k then g else 0 := by
  simp only [accGain, run, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
  rw [Finset.sum_ite_eq (Finset.range (k + 1)) f (fun _ => g)]
  simp [Nat.lt_succ_iff]

theorem a3 (net W s) : HA3 (run net W 1 s) where
  fresh _ _ h := h.ne
  enters k := by rw [accGain_run]; simp [run]
  none_early k f hf := by
    have : ¬ f ≤ k := fun h => hf f h rfl
    rw [accGain_run, if_neg this]; simp

theorem a4 (net W g) : HA4 (run net W g 0) := ⟨fun _ _ => by simp [run]⟩

theorem not_a1 : ∃ R, ¬ HA1 R ∧ HA2 R ∧ HA3 R ∧ HA4 R :=
  ⟨run 1 0 1 0, fun h => by
    have := h.decomp 0 () 0
    simp [run, logits_zero_right] at this
    exact absurd this (by norm_num), a2 _ _ _, a3 _ _ _, a4 _ _ _⟩

theorem not_a2 : ∃ R, HA1 R ∧ ¬ HA2 R ∧ HA3 R ∧ HA4 R := by
  let W : Params (Fin 2) Unit := EuclideanSpace.single (0, ()) 1
  refine ⟨run 0 W 1 0, a1 _ _ _, fun h => ?_, a3 _ _ _, a4 _ _ _⟩
  obtain ⟨V, hV, hd⟩ := h.near 0 trivial
  have hWV : W = V := sub_eq_zero.mp (norm_le_zero_iff.mp hd)
  subst hWV
  have h1 : obj (fun _ : Unit => 1) (fun _ => (⟨0, fun _ => 1 / 2⟩ : Example (Fin 2) Unit)) 1 W
      ≤ obj (fun _ : Unit => 1) (fun _ => (⟨0, fun _ => 1 / 2⟩ : Example (Fin 2) Unit)) 1 0 :=
    hV (Set.mem_univ 0)
  rw [obj_eq W] at h1
  have : ‖W‖ = 1 := by simp [W]
  rw [this] at h1
  norm_num at h1

theorem not_a3 : ∃ R, HA1 R ∧ HA2 R ∧ ¬ HA3 R ∧ HA4 R :=
  ⟨run 0 0 2 0, a1 _ _ _, a2 _ _ _, fun h => by
    have := h.enters 0
    rw [accGain_run] at this
    simp [run] at this
    norm_num at this, a4 _ _ _⟩

theorem not_a4 : ∃ R, HA1 R ∧ HA2 R ∧ HA3 R ∧ ¬ HA4 R :=
  ⟨run 0 0 1 1, a1 _ _ _, a2 _ _ _, a3 _ _ _, fun h => by
    have := h.shift () 0
    simp [run] at this
    exact absurd this (by norm_num)⟩

/-- Consistency: all four axioms hold together in one model. -/
theorem consistent : ∃ R, HA1 R ∧ HA2 R ∧ HA3 R ∧ HA4 R :=
  ⟨run 0 0 1 0, a1 _ _ _, a2 _ _ _, a3 _ _ _, a4 _ _ _⟩

end FiveAxioms.CounterModel
