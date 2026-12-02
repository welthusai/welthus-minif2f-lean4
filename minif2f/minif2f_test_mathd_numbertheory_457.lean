import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_457
  (n : ℕ)
  (h₀ : 0 < n)
  (h₁ : 80325∣(n !)) :
  17 ≤ n := by
  have h₁₇ : 17 ∣ n ! := dvd_trans (by norm_num : 17 ∣ 80325) h₁
  have hprime : Nat.Prime 17 := by norm_num
  exact hprime.dvd_factorial.mp h₁₇