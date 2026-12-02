import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_170
  (S : Finset ℤ)
  (h₀ : ∀ (n : ℤ), n ∈ S ↔ abs (n - 2) ≤ 5 + 6 / 10) :
  S.card = 11 := by
  have hdiv : (5 + 6 / 10 : ℤ) = 5 := by norm_num
  have hS : S = Finset.Icc (-3 : ℤ) 7 := by
    ext n
    rw [h₀ n, hdiv, Finset.mem_Icc, abs_le]
    omega
  rw [hS]
  rw [Int.card_Icc]
  norm_num
  rfl