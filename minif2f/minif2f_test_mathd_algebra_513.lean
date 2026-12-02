import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_513
  (a b : ℝ)
  (h₀ : 3 * a + 2 * b = 5)
  (h₁ : a + b = 2) :
  a = 1 ∧ b = 1 := by
  constructor
  · have h₂ : b = 2 - a := by linarith
    rw [h₂] at h₀
    linarith
  · have h₂ : a = 2 - b := by linarith
    rw [h₂] at h₀
    linarith