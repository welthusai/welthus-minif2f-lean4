import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2020_p6
  (n : ℕ)
  (h₀ : 9 ≤ n) :
  ∃ (x : ℕ), (x : ℝ)^2 = (Nat.factorial (n + 2) - Nat.factorial (n + 1)) / n ! := by
  use n + 1
  have h₁ : Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) := by
    rw [Nat.factorial_succ]
  have h₂ : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := by
    rw [Nat.factorial_succ]
  have h₃ : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
  have h₄ : (Nat.factorial (n + 2) - Nat.factorial (n + 1) : ℝ) =
      ((n + 1) * (n + 1) * Nat.factorial n : ℝ) := by
    rw [h₁, h₂]
    push_cast
    ring
  rw [h₄]
  have h₅ : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast h₃
  field_simp [h₅]
  push_cast
  ring