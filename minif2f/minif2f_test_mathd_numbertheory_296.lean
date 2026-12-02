import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_296
  (n : ℕ)
  (h₀ : 2 ≤ n)
  (h₁ : ∃ x, x^3 = n)
  (h₂ : ∃ t, t^4 = n) :
  4096 ≤ n := by
  rcases h₁ with ⟨x, rfl⟩
  rcases h₂ with ⟨t, ht⟩
  by_contra! h
  have hx : 2 ≤ x := by
    by_contra! hx
    interval_cases x <;> norm_num at h₀
  have hx' : x < 16 := by
    by_contra! hx'
    have hxle : 16 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx' 3
    norm_num at hxle
    omega
  have ht' : t < 8 := by
    by_contra! ht'
    have htle : 8 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht' 4
    norm_num at htle
    omega
  interval_cases x <;> interval_cases t <;> norm_num at ht