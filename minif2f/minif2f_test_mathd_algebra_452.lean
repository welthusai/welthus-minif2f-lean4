import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_452
  (a : ℕ → ℝ)
  (h₀ : ∀ n, a (n + 2) - a (n + 1) = a (n + 1) - a n)
  (h₁ : a 1 = 2 / 3)
  (h₂ : a 9 = 4 / 5) :
  a 5 = 11 / 15 := by
  have e0 := h₀ 0
  have e1 := h₀ 1
  have e2 := h₀ 2
  have e3 := h₀ 3
  have e4 := h₀ 4
  have e5 := h₀ 5
  have e6 := h₀ 6
  have e7 := h₀ 7
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  norm_num at h₁ h₂ ⊢
  linarith