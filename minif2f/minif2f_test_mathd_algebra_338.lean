import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_338
  (a b c : ℝ)
  (h₀ : 3 * a + b + c = -3)
  (h₁ : a + 3 * b + c = 9)
  (h₂ : a + b + 3 * c = 19) :
  a * b * c = -56 := by
  have h₃ : a = -4 := by
    linarith
  have h₄ : b = 2 := by
    linarith
  have h₅ : c = 7 := by
    linarith
  rw [h₃, h₄, h₅]
  norm_num