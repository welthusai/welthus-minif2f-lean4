import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_484 :
  Real.log 27 / Real.log 3 = 3 := by
  have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
  rw [h27, Real.log_pow]
  norm_num