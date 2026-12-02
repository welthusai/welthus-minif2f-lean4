import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_sqineq_unitcircatbpabsamblt1
  (a b: ℝ)
  (h₀ : a^2 + b^2 = 1) :
  a * b + |a - b| ≤ 1 := by
  rcases le_or_gt 0 (a - b) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (a - b - 1)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg (b - a - 1)]