import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_absxm1pabsxpabsxp1eqxp2_0leqxleq1
  (x : ℝ)
  (h₀ : abs (x - 1) + abs x + abs (x + 1) = x + 2) :
  0 ≤ x ∧ x ≤ 1 := by
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · exact ⟨hx0, hx1⟩
    · rw [abs_of_pos (show 0 < x - 1 by linarith),
        abs_of_pos (show 0 < x by linarith),
        abs_of_pos (show 0 < x + 1 by linarith)] at h₀
      exfalso
      nlinarith
  · have hxneg : x < 0 := by linarith
    by_cases hx1 : 0 ≤ x + 1
    · rw [abs_of_neg (show x - 1 < 0 by linarith),
        abs_of_neg hxneg, abs_of_nonneg hx1] at h₀
      exfalso
      nlinarith
    · have hx1neg : x + 1 < 0 := by linarith
      rw [abs_of_neg (show x - 1 < 0 by linarith),
        abs_of_neg hxneg, abs_of_neg hx1neg] at h₀
      exfalso
      nlinarith