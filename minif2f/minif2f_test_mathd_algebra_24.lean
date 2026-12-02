import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_24
  (x : ℝ)
  (h₀ : x / 50 = 40) :
  x = 2000 := by
  have h₁ : x = 40 * 50 := by
    field_simp at h₀
    linarith
  norm_num at h₁
  exact h₁