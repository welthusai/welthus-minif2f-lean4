import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_332
  (x y : ℝ)
  (h₀ : (x + y) / 2 = 7)
  (h₁ : Real.sqrt (x * y) = Real.sqrt 19) :
  x^2 + y^2 = 158 := by
  have hxy_nonneg : 0 ≤ x * y := by
    by_contra h
    have hxy_neg : x * y < 0 := lt_of_not_ge h
    have hsqrt_xy : Real.sqrt (x * y) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hxy_neg.le
    have hsqrt_19_pos : 0 < Real.sqrt (19 : ℝ) :=
      Real.sqrt_pos.2 (by norm_num)
    rw [hsqrt_xy] at h₁
    linarith
  have hxy : x * y = 19 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h₁
    change Real.sqrt (x * y) ^ 2 = Real.sqrt 19 ^ 2 at h
    rw [Real.sq_sqrt hxy_nonneg,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)] at h
    exact h
  have hsum : x + y = 14 := by linarith
  calc
    x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y) := by ring
    _ = 14 ^ 2 - 2 * 19 := by rw [hsum, hxy]
    _ = 158 := by norm_num