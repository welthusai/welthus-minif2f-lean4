import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_314
  (r n : ℕ)
  (h₀ : r = 1342 % 13)
  (h₁ : 0 < n)
  (h₂ : 1342∣n)
  (h₃ : n % 13 < r) :
  6710 ≤ n := by
  have hr : r = 3 := by
    norm_num [h₀]
  rw [hr] at h₃
  obtain ⟨k, hk⟩ := h₂
  have hk5 : 5 ≤ k := by
    by_contra! hk
    interval_cases k <;> simp_all <;> omega
  calc
    6710 = 1342 * 5 := by norm_num
    _ ≤ 1342 * k := by omega
    _ = n := hk.symm