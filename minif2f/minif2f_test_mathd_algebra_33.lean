import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_33
  (x y z : ℝ)
  (h₀ : x ≠ 0)
  (h₁ : 2 * x = 5 * y)
  (h₂ : 7 * y = 10 * z) :
  z / x = 7 / 25 := by
  have hx : x ≠ 0 := h₀
  have hy : y ≠ 0 := by
    intro hy0
    have : 2 * x = 0 := by rw [h₁, hy0]; ring
    have : x = 0 := by linarith
    exact hx this
  have hz : z ≠ 0 := by
    intro hz0
    have : 7 * y = 0 := by rw [h₂, hz0]; ring
    have : y = 0 := by linarith
    exact hy this
  have hxy : y = 2 * x / 5 := by linarith
  have hyz : z = 7 * y / 10 := by linarith
  rw [hyz, hxy]
  field_simp
  ring