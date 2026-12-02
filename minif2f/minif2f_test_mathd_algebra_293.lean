import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_293
  (x : NNReal) :
  Real.sqrt (60 * x) * Real.sqrt (12 * x) * Real.sqrt (63 * x) = 36 * x * Real.sqrt (35 * x) := by
  have hx : (0 : ℝ) ≤ x := x.2
  have h1 : Real.sqrt (60 * x) = Real.sqrt 60 * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt (12 * x) = Real.sqrt 12 * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
  have h3 : Real.sqrt (63 * x) = Real.sqrt 63 * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
  have h4 : Real.sqrt (35 * x) = Real.sqrt 35 * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
  rw [h1, h2, h3, h4]
  have hsq : Real.sqrt x * Real.sqrt x = x := by
    calc
      Real.sqrt x * Real.sqrt x = (Real.sqrt x) ^ 2 := by ring
      _ = x := Real.sq_sqrt hx
  have h60 : Real.sqrt 60 = 2 * Real.sqrt 15 := by
    rw [show (60 : ℝ) = 4 * 15 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have h63 : Real.sqrt 63 = 3 * Real.sqrt 7 := by
    rw [show (63 : ℝ) = 9 * 7 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h60, h12, h63]
  have h15_3 : Real.sqrt 15 * Real.sqrt 3 = 3 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15)]
    rw [show (15 * 3 : ℝ) = 9 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have h5_7 : Real.sqrt 5 * Real.sqrt 7 = Real.sqrt 35 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have key : (2 * Real.sqrt 15 * Real.sqrt x) * (2 * Real.sqrt 3 * Real.sqrt x) *
      (3 * Real.sqrt 7 * Real.sqrt x) = 36 * x * (Real.sqrt 35 * Real.sqrt x) := by
    have e1 : (2 * Real.sqrt 15 * Real.sqrt x) * (2 * Real.sqrt 3 * Real.sqrt x) *
        (3 * Real.sqrt 7 * Real.sqrt x)
        = 12 * (Real.sqrt 15 * Real.sqrt 3) * Real.sqrt 7 *
          (Real.sqrt x * Real.sqrt x * Real.sqrt x) := by ring
    rw [e1, h15_3]
    have e2 : 12 * (3 * Real.sqrt 5) * Real.sqrt 7 *
        (Real.sqrt x * Real.sqrt x * Real.sqrt x)
        = 36 * (Real.sqrt 5 * Real.sqrt 7) * (Real.sqrt x * Real.sqrt x) * Real.sqrt x := by
      ring
    rw [e2, h5_7, hsq]
    ring
  exact key