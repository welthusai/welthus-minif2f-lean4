import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1983_p2
  (x p : ℝ)
  (f : ℝ → ℝ)
  (h₀ : 0 < p ∧ p < 15)
  (h₁ : p ≤ x ∧ x ≤ 15)
  (h₂ : f x = abs (x - p) + abs (x - 15) + abs (x - p - 15)) :
  15 ≤ f x := by
  rw [h₂]
  have hxp : 0 ≤ x - p := by linarith [h₁.1]
  have hx15 : x - 15 ≤ 0 := by linarith [h₁.2]
  have hxp15 : x - p - 15 ≤ 0 := by linarith [h₁.2]
  rw [abs_of_nonneg hxp, abs_of_nonpos hx15, abs_of_nonpos hxp15]
  have : x - p + (15 - x) + (p + 15 - x) = 30 - x - p + p := by ring
  nlinarith [h₁.1, h₁.2, h₀.1, h₀.2]