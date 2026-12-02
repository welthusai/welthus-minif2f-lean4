import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_392
  (n : ℕ)
  (h₀ : Even n)
  (h₁ : ((n:ℤ) - 2)^2 + (n:ℤ)^2 + ((n:ℤ) + 2)^2 = 12296) :
  ((n - 2) * n * (n + 2)) / 8 = 32736 := by
  have hn_sq : (n : ℤ) ^ 2 = 4096 := by
    nlinarith [h₁]
  have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hfactor : ((n : ℤ) - 64) * ((n : ℤ) + 64) = 0 := by
    nlinarith [hn_sq]
  have hn : (n : ℤ) = 64 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith
    · linarith
  have hn_nat : n = 64 := by
    exact_mod_cast hn
  subst n
  norm_num