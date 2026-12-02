import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2013_p4 :
  (2^2014 + 2^2012) / (2^2014 - 2^2012) = (5:ℝ) / 3 := by
  have h : (2 : ℝ) ^ 2014 = 4 * 2 ^ 2012 := by
    rw [show 2014 = 2012 + 2 by norm_num, pow_add]
    norm_num <;> ring
  have hpos : (0 : ℝ) < 2 ^ 2012 := by positivity
  have hne : 4 * (2 : ℝ) ^ 2012 - 2 ^ 2012 ≠ 0 := by
    rw [show 4 * (2 : ℝ) ^ 2012 - 2 ^ 2012 = 3 * 2 ^ 2012 by ring]
    exact mul_ne_zero (by norm_num) (ne_of_gt hpos)
  rw [h, div_eq_div_iff hne (by norm_num : (3 : ℝ) ≠ 0)]
  ring