import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # FC5: attention-enclosure lemmas for FC-DEF-E (generic, dimension-free)

* `lp_dual_le`: for `a` in a box `[lo, hi]` with `∑ a = 1`, every `λ` gives `∑ a w ≤ λ + ∑ max (hi (w - λ)) (lo (w - λ))`
  (the bound `fiveax.fc.twin_iv.lp_up` evaluates at the greedy breakpoint).
* `ratio_le_vertex`: for positive weights `e` in a box `[l, u]`, the ratio `∑ e w / ∑ e` is at most its value at a threshold vertex
  (`u` where `w ≥ θ`, `l` elsewhere) for some threshold `θ ∈ {w j}` or no key at all (all lower ends); this is the Vertex-Softmax
  directional optimum of `fiveax.fc.twin_iv.vertex_up`, which takes the maximum over every threshold. -/

open Finset

namespace FiveAxioms.FC

variable {ι : Type*}

theorem lp_dual_le (s : Finset ι) (a lo hi w : ι → ℝ) (ha : ∀ j ∈ s, lo j ≤ a j ∧ a j ≤ hi j) (hs : ∑ j ∈ s, a j = 1) (lam : ℝ) :
    ∑ j ∈ s, a j * w j ≤ lam + ∑ j ∈ s, max (hi j * (w j - lam)) (lo j * (w j - lam)) := by
  have h1 : ∑ j ∈ s, a j * w j = lam + ∑ j ∈ s, a j * (w j - lam) := by
    have : ∑ j ∈ s, a j * (w j - lam) = ∑ j ∈ s, a j * w j - lam * ∑ j ∈ s, a j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hs]; ring
  rw [h1]; gcongr with j hj
  obtain ⟨hl, hh⟩ := ha j hj
  rcases le_total 0 (w j - lam) with h | h
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_right hh h)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_right hl h)

/-- Threshold vertex: upper end on keys with `w ≥ θ`, lower end elsewhere (`θ = none`: lower ends everywhere). -/
noncomputable def vtx (l u w : ι → ℝ) (θ : Option ℝ) (j : ι) : ℝ :=
  match θ with
  | none => l j
  | some t => if t ≤ w j then u j else l j

theorem ratio_le_vertex [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty) (e l u w : ι → ℝ) (hl : ∀ j ∈ s, 0 < l j)
    (he : ∀ j ∈ s, l j ≤ e j ∧ e j ≤ u j) :
    ∃ θ ∈ insert none ((s.image w).image some),
      (∑ j ∈ s, e j * w j) / ∑ j ∈ s, e j ≤ (∑ j ∈ s, vtx l u w θ j * w j) / ∑ j ∈ s, vtx l u w θ j := by
  set F := (∑ j ∈ s, e j * w j) / ∑ j ∈ s, e j
  have epos : 0 < ∑ j ∈ s, e j := Finset.sum_pos (fun j hj => lt_of_lt_of_le (hl j hj) (he j hj).1) hne
  -- the vertex v_j = u_j if w_j ≥ F else l_j, written as a threshold vertex
  have key : ∀ θ : Option ℝ, (∀ j ∈ s, (∃ t, θ = some t ∧ t ≤ w j) ↔ F ≤ w j) →
      F ≤ (∑ j ∈ s, vtx l u w θ j * w j) / ∑ j ∈ s, vtx l u w θ j := by
    intro θ hθ
    have vpos : ∀ j ∈ s, 0 < vtx l u w θ j := by
      intro j hj; rcases θ with _ | t
      · exact hl j hj
      · simp only [vtx]; split_ifs
        · exact lt_of_lt_of_le (hl j hj) ((he j hj).1.trans (he j hj).2)
        · exact hl j hj
    have Vpos : 0 < ∑ j ∈ s, vtx l u w θ j := Finset.sum_pos vpos hne
    have hterm : ∀ j ∈ s, e j * (w j - F) ≤ vtx l u w θ j * (w j - F) := by
      intro j hj
      by_cases hF : F ≤ w j
      · obtain ⟨t, rfl, ht⟩ := (hθ j hj).2 hF
        simp only [vtx, ht, ite_true]; exact mul_le_mul_of_nonneg_right (he j hj).2 (by linarith)
      · have hn : ¬ ∃ t, θ = some t ∧ t ≤ w j := fun h => hF ((hθ j hj).1 h)
        have : vtx l u w θ j = l j := by
          rcases θ with _ | t
          · rfl
          · have ht : ¬ t ≤ w j := fun ht => hn ⟨t, rfl, ht⟩
            simp only [vtx, ht, ite_false]
        rw [this]; exact mul_le_mul_of_nonpos_right (he j hj).1 (by linarith)
    have h0 : ∑ j ∈ s, e j * (w j - F) = 0 := by
      have : ∑ j ∈ s, e j * (w j - F) = ∑ j ∈ s, e j * w j - F * ∑ j ∈ s, e j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; simp only [F]; field_simp; ring
    have hsum : 0 ≤ ∑ j ∈ s, vtx l u w θ j * (w j - F) := h0 ▸ Finset.sum_le_sum hterm
    rw [le_div_iff₀ Vpos]
    have : ∑ j ∈ s, vtx l u w θ j * (w j - F) = ∑ j ∈ s, vtx l u w θ j * w j - F * ∑ j ∈ s, vtx l u w θ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  by_cases hex : ∃ j ∈ s, F ≤ w j
  · -- θ = the least key value ≥ F
    set S := (s.filter fun j => F ≤ w j).image w
    have hS : S.Nonempty := by obtain ⟨j, hj, hjF⟩ := hex; exact ⟨w j, Finset.mem_image_of_mem w (Finset.mem_filter.2 ⟨hj, hjF⟩)⟩
    set t := S.min' hS
    have htS : t ∈ S := Finset.min'_mem S hS
    obtain ⟨j0, hj0, hj0t⟩ := Finset.mem_image.1 htS
    have hFt : F ≤ t := hj0t ▸ (Finset.mem_filter.1 hj0).2
    refine ⟨some t, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_image.2 ⟨j0, (Finset.mem_filter.1 hj0).1, hj0t⟩, rfl⟩), ?_⟩
    apply key; intro j hj; constructor
    · rintro ⟨t', ht', htw⟩; cases ht'; exact hFt.trans htw
    · intro hF; exact ⟨t, rfl, Finset.min'_le S (w j) (Finset.mem_image_of_mem w (Finset.mem_filter.2 ⟨hj, hF⟩))⟩
  · push Not at hex
    refine ⟨none, Finset.mem_insert_self _ _, key none ?_⟩
    intro j hj; constructor
    · rintro ⟨t, h, _⟩; cases h
    · intro h; exact absurd h (not_le.2 (hex j hj))

end FiveAxioms.FC
