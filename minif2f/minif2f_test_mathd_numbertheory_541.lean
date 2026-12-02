import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_541
  (m n : ℕ)
  (h₀ : 1 < m)
  (h₁ : 1 < n)
  (h₂ : m * n = 2005) :
  m + n = 406 := by
  have h_div : m ∣ 2005 := ⟨n, h₂.symm⟩
  have h_mem : m ∈ Nat.divisors 2005 := Nat.mem_divisors.mpr ⟨h_div, by norm_num⟩
  have h_d : Nat.divisors 2005 = {1, 5, 401, 2005} := by decide
  rw [h_d] at h_mem
  simp at h_mem
  rcases h_mem with rfl | rfl | rfl | rfl
  · omega
  · have : n = 401 := by omega
    omega
  · have : n = 5 := by omega
    omega
  · omega