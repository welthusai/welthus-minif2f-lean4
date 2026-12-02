import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_sqineq_36azm9asqle36zsq (z a : ℝ) : 36 * (a * z) - 9 * a ^ 2 ≤ 36 * z ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * z), sq_nonneg (a + 2 * z), sq_nonneg (2 * z - a),
    sq_nonneg (2 * z + a), sq_nonneg (a - 2 * z + 2 * z), sq_nonneg (a + 2 * z - 2 * z)]