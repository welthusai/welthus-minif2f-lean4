import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem numbertheory_aoddbdiv4asqpbsqmod8eq1
  (a : ℤ)
  (b : ℤ)
  (h₀ : Odd a)
  (h₁ : 4 ∣ b)
  (h₂ : b >= 0) :
  (a^2 + b^2) % 8 = 1 := by
  rcases h₀ with ⟨k, hk⟩
  rcases h₁ with ⟨m, hm⟩
  subst a
  subst b
  have hk2 : (2 : ℤ) ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j * (k + 1), ?_⟩
      rw [hj]
      ring
    · refine ⟨k * (j + 1), ?_⟩
      rw [hj]
      ring
  obtain ⟨t, ht⟩ := hk2
  have hmain : (2 * k + 1) ^ 2 + (4 * m) ^ 2 = 8 * (t + 2 * m ^ 2) + 1 := by
    calc
      (2 * k + 1) ^ 2 + (4 * m) ^ 2 = 4 * (k * (k + 1)) + 16 * m ^ 2 + 1 := by
        ring
      _ = 4 * (2 * t) + 16 * m ^ 2 + 1 := by
        rw [ht]
      _ = 8 * (t + 2 * m ^ 2) + 1 := by
        ring
  rw [hmain]
  omega