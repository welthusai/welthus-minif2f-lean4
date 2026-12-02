import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_196
  (S : Finset ℝ)
  (h₀ : ∀ (x : ℝ), x ∈ S ↔ abs (2 - x) = 3) :
  ∑ k ∈ S, k = 4 := by
  have hS : S = ({-1, 5} : Finset ℝ) := by
    ext x
    rw [h₀]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 3)]
    constructor
    · intro h
      rcases h with h | h
      · left
        linarith
      · right
        linarith
    · intro h
      rcases h with h | h
      · left
        rw [h]
        norm_num
      · right
        rw [h]
        norm_num
  rw [hS]
  norm_num