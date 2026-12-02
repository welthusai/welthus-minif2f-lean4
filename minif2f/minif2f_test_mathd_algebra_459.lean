import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_459
  (a b c d : ℚ)
  (h₀ : 3 * a = b + c + d)
  (h₁ : 4 * b = a + c + d)
  (h₂ : 2 * c = a + b + d)
  (h₃ : 8 * a + 10 * b + 6 * c = 24) :
  ↑d.den + d.num = 28 := by
  have hd : d = 13 / 15 := by
    linear_combination
      (-29 / 90 : ℚ) * h₀ + (-49 / 180 : ℚ) * h₁ +
        (-73 / 180 : ℚ) * h₂ + (13 / 360 : ℚ) * h₃
  rw [hd]
  norm_num