import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1990_p4
  (x : ℝ)
  (h₀ : 0 < x)
  (h₁ : x^2 - 10 * x - 29 ≠ 0)
  (h₂ : x^2 - 10 * x - 45 ≠ 0)
  (h₃ : x^2 - 10 * x - 69 ≠ 0)
  (h₄ : 1 / (x^2 - 10 * x - 29) + 1 / (x^2 - 10 * x - 45) - 2 / (x^2 - 10 * x - 69) = 0) :
  x = 13 := by
  have h₁' : x * (x - 10) - 29 ≠ 0 := by
    rw [show x * (x - 10) - 29 = x^2 - 10 * x - 29 by ring]
    exact h₁
  have h₂' : x * (x - 10) - 45 ≠ 0 := by
    rw [show x * (x - 10) - 45 = x^2 - 10 * x - 45 by ring]
    exact h₂
  have h₃' : x * (x - 10) - 69 ≠ 0 := by
    rw [show x * (x - 10) - 69 = x^2 - 10 * x - 69 by ring]
    exact h₃
  have h := h₄
  field_simp [h₁, h₂, h₃, h₁', h₂', h₃'] at h
  ring_nf at h
  have hkey : x^2 - 10 * x - 39 = 0 := by
    nlinarith [h]
  have hfac : (x - 13) * (x + 3) = 0 := by
    nlinarith [hkey]
  rcases mul_eq_zero.mp hfac with hx | hx
  · linarith
  · linarith