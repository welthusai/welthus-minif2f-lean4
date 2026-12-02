import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_270
  (f : ℝ → ℝ)
  (h₀ : ∀ x, x ≠ -2 -> f x = 1 / (x + 2)) :
  f (f 1) = 3/7 := by
  have h1 : f 1 = 1 / (1 + 2) := h₀ 1 (by norm_num)
  have h2 : f 1 = 1 / 3 := by
    rw [h1]
    norm_num
  have h3 : f (f 1) = 1 / (f 1 + 2) := by
    apply h₀
    rw [h2]
    norm_num
  rw [h3, h2]
  norm_num