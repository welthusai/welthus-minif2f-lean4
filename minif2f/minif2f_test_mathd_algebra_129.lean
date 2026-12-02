import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_129
  (a : ℝ)
  (h₀ : a ≠ 0)
  (h₁ : 8⁻¹ / 4⁻¹ - a⁻¹ = 1) :
  a = -2 := by
  have h₂ : (8⁻¹ : ℝ) / 4⁻¹ = 1 / 2 := by norm_num
  rw [h₂] at h₁
  have h₃ : a⁻¹ = -(1 / 2) := by linarith
  have h₄ : a = (a⁻¹)⁻¹ := by field_simp
  rw [h₃] at h₄
  rw [h₄]
  norm_num