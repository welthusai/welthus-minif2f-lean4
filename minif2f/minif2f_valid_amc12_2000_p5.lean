import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12_2000_p5 (x p : ℝ) (h₀ : x < 2) (h₁ : abs (x - 2) = p) : x - p = 2 - 2 * p := by
  have hx2 : x - 2 < 0 := by linarith
  have h_abs : abs (x - 2) = -(x - 2) := abs_of_neg hx2
  rw [h_abs] at h₁
  -- h₁ : -(x - 2) = p, i.e., 2 - x = p
  linarith