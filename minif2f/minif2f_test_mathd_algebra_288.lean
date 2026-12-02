import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_288
  (x y : ℝ)
  (n : NNReal)
  (h₀ : x < 0 ∧ y < 0)
  (h₁ : abs y = 6)
  (h₂ : Real.sqrt ((x - 8)^2 + (y - 3)^2) = 15)
  (h₃ : Real.sqrt (x^2 + y^2) = Real.sqrt n) :
  n = 52 := by
  have hy : y = -6 := by
    have hy0 : y ≤ 0 := le_of_lt h₀.2
    rw [abs_of_nonpos hy0] at h₁
    linarith
  have hdist : (x - 8) ^ 2 + (y - 3) ^ 2 = 225 := by
    have hnon : 0 ≤ (x - 8) ^ 2 + (y - 3) ^ 2 := by positivity
    have hsq := Real.sq_sqrt hnon
    rw [h₂] at hsq
    nlinarith
  have hx_sq : (x - 8) ^ 2 = 144 := by
    rw [hy] at hdist
    nlinarith
  have hx_cases : x - 8 = 12 ∨ x - 8 = -12 := by
    have hfactor : (x - 8 - 12) * (x - 8 + 12) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfactor with h | h
    · left
      linarith
    · right
      linarith
  have hx : x = -4 := by
    rcases hx_cases with h | h
    · linarith [h₀.1]
    · linarith
  have hxy : x ^ 2 + y ^ 2 = 52 := by
    rw [hx, hy]
    norm_num
  rw [hxy] at h₃
  have hsq : (√52 : ℝ) ^ 2 = (√(n : ℝ)) ^ 2 := by
    rw [h₃]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 52),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))] at hsq
  exact_mod_cast hsq.symm