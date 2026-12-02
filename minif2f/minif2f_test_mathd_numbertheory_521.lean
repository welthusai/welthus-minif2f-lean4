import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_521
  (m n : ℕ)
  (h₀ : Even m)
  (h₁ : Even n)
  (h₂ : m - n = 2)
  (h₃ : m * n = 288) :
  m = 18 := by
  have hmn : n ≤ m := by omega
  have hsub : m = n + 2 := by omega
  rw [hsub] at h₃
  have : n * (n + 2) = 288 := by
    rw [Nat.mul_comm] at h₃
    exact h₃
  have hn : n = 16 := by
    nlinarith [sq_nonneg (n - 16)]
  omega