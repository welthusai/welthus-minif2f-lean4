import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_215
  (S : Finset ℝ)
  (h₀ : ∀ (x : ℝ), x ∈ S ↔ (x + 3)^2 = 121) :
  ∑ k ∈ S, k = -6 := by
  have h₁ : (8 : ℝ) ∈ S := by
    rw [h₀]
    norm_num
  have h₂ : (-14 : ℝ) ∈ S := by
    rw [h₀]
    norm_num
  have h₃ : ∀ x : ℝ, x ∈ S → x = 8 ∨ x = -14 := by
    intro x hx
    rw [h₀] at hx
    have : (x + 3)^2 = 11^2 := by norm_num at hx ⊢; exact hx
    have h : x + 3 = 11 ∨ x + 3 = -11 := by
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    cases h with
    | inl h => left; linarith
    | inr h => right; linarith
  have h₄ : S = {8, -14} := by
    ext x
    constructor
    · intro hx
      rcases h₃ x hx with rfl | rfl
      · simp
      · simp
    · intro hx
      simp at hx
      rcases hx with rfl | rfl
      · exact h₁
      · exact h₂
  rw [h₄]
  norm_num