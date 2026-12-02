import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2009_p6
  (m n p q : ℝ)
  (h₀ : p = 2 ^ m)
  (h₁ : q = 3 ^ n) :
  p^(2 * n) * (q^m) = 12^(m * n) := by
  subst h₀ h₁
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  rw [show (2:ℝ) ^ (m * (2 * n)) * 3 ^ (n * m) = 2 ^ (m * (2 * n)) * 3 ^ (m * n) by ring_nf]
  rw [show (2:ℝ) ^ (m * (2 * n)) = 2 ^ (2 * (m * n)) by ring_nf]
  rw [show (2:ℝ) ^ (2 * (m * n)) = (2^2) ^ (m * n) by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]; ring_nf]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  rw [show (4:ℝ) ^ (m * n) * 3 ^ (m * n) = (4 * 3) ^ (m * n) by
    rw [Real.mul_rpow (by positivity) (by positivity)]]
  norm_num