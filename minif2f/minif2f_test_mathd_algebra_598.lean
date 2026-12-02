import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_598
  (a b c d : ℝ)
  (h₁ : ((4:ℝ)^a) = 5)
  (h₂ : ((5:ℝ)^b) = 6)
  (h₃ : ((6:ℝ)^c) = 7)
  (h₄ : ((7:ℝ)^d) = 8) :
  a * b * c * d = 3 / 2 := by
  have h4pos : (0:ℝ) < 4 := by norm_num
  have h5pos : (0:ℝ) < 5 := by norm_num
  have h6pos : (0:ℝ) < 6 := by norm_num
  have h7pos : (0:ℝ) < 7 := by norm_num

  have ha : a = Real.log 5 / Real.log 4 := by
    have := congrArg Real.log h₁
    rw [Real.log_rpow h4pos] at this
    field_simp [Real.log_ne_zero_of_pos_of_ne_one h4pos (by norm_num : (4:ℝ) ≠ 1)] at this ⊢
    linarith

  have hb : b = Real.log 6 / Real.log 5 := by
    have := congrArg Real.log h₂
    rw [Real.log_rpow h5pos] at this
    field_simp [Real.log_ne_zero_of_pos_of_ne_one h5pos (by norm_num : (5:ℝ) ≠ 1)] at this ⊢
    linarith

  have hc : c = Real.log 7 / Real.log 6 := by
    have := congrArg Real.log h₃
    rw [Real.log_rpow h6pos] at this
    field_simp [Real.log_ne_zero_of_pos_of_ne_one h6pos (by norm_num : (6:ℝ) ≠ 1)] at this ⊢
    linarith

  have hd : d = Real.log 8 / Real.log 7 := by
    have := congrArg Real.log h₄
    rw [Real.log_rpow h7pos] at this
    field_simp [Real.log_ne_zero_of_pos_of_ne_one h7pos (by norm_num : (7:ℝ) ≠ 1)] at this ⊢
    linarith

  rw [ha, hb, hc, hd]
  have h4ne : Real.log 4 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h4pos (by norm_num)
  have h5ne : Real.log 5 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h5pos (by norm_num)
  have h6ne : Real.log 6 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h6pos (by norm_num)
  have h7ne : Real.log 7 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h7pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h8, h4]
  have h2ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
  field_simp [h2ne]