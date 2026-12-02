import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2021_p9 :
  (Real.log 80 / Real.log 2) / (Real.log 2 / Real.log 40) - (Real.log 160 / Real.log 2) / (Real.log 2 / Real.log 20) = 2 := by
  have h2 : Real.log 2 ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · norm_num
    · norm_num
  have h5 : Real.log 5 ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · norm_num
    · norm_num
  have h80 : Real.log 80 = 4 * Real.log 2 + Real.log 5 := by
    rw [show (80 : ℝ) = 16 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    ring
  have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 8 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    ring
  have h160 : Real.log 160 = 5 * Real.log 2 + Real.log 5 := by
    rw [show (160 : ℝ) = 32 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    ring
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    ring
  rw [h80, h40, h160, h20]
  field_simp [h2]
  ring