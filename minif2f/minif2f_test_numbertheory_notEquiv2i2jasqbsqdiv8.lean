import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem numbertheory_notEquiv2i2jasqbsqdiv8 :
  ¬ (∀ a b : ℤ, (∃ i j, a = 2*i ∧ b=2*j) ↔ (∃ k, a^2 + b^2 = 8*k)) := by
  intro h
  have hEven : ∃ i j : ℤ, (2 : ℤ) = 2 * i ∧ (0 : ℤ) = 2 * j := by
    exact ⟨1, 0, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := (h 2 0).mp hEven
  have hk' : (4 : ℤ) = 8 * k := by
    calc
      (4 : ℤ) = 2 ^ 2 + 0 ^ 2 := by norm_num
      _ = 8 * k := hk
  omega