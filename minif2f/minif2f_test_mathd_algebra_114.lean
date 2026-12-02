import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_114
  (a : ℝ)
  (h₀ : a = 8) :
  (16 * (a^2) ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) = 4 := by
  subst h₀
  have h1 : (8 : ℝ) ^ 2 = 64 := by norm_num
  rw [h1]
  have h2 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
    rw [show (64 : ℝ) = 4 ^ 3 by norm_num]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  rw [h2]
  norm_num
  rw [show (64 : ℝ) = 4 ^ 3 by norm_num]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num