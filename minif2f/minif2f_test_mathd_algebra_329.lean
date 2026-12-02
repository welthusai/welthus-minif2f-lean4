import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_329
  (x y : ℝ)
  (h₀ : 3 * y = x)
  (h₁ : 2 * x + 5 * y = 11) :
  x + y = 4 := by
  rw [← h₀] at h₁
  have h₂ : 11 * y = 11 := by linarith
  have h₃ : y = 1 := by linarith
  have h₄ : x = 3 := by rw [← h₀]; linarith
  linarith