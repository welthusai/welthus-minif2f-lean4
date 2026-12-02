import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_234
  (a b : ℕ)
  (h₀ : 1 ≤ a ∧ a ≤ 9 ∧ b ≤ 9)
  (h₁ : (10 * a + b)^3 = 912673) :
  a + b = 16 := by
  have h₂ : 10 * a + b = 97 := by
    have h₂ : (10 * a + b)^3 = 97^3 := by
      norm_num at h₁ ⊢
      exact h₁
    exact Nat.pow_left_injective (by norm_num) h₂
  omega