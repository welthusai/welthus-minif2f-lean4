import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_142
  (m b : ℝ)
  (h₀ : m * 7 + b = -1)
  (h₁ : m * (-1) + b = 7) :
  m + b = 5 := by
  have h₂ : m * 7 + b - (m * (-1) + b) = -1 - 7 := by rw [h₀, h₁]
  have h₃ : m * 7 + b - (m * (-1) + b) = m * 8 := by ring
  have h₄ : m * 8 = -8 := by linarith
  have h₅ : m = -1 := by linarith
  have h₆ : b = 6 := by
    have : m * (-1) + b = 7 := h₁
    rw [h₅] at this
    linarith
  rw [h₅, h₆]
  norm_num