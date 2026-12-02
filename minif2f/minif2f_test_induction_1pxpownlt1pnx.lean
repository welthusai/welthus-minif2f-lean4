import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem induction_1pxpownlt1pnx
  (x : ℝ)
  (n : ℕ)
  (h₀ : -1 < x)
  (h₁ : 0 < n) :
  (1 + ↑n*x) ≤ (1 + x)^(n:ℕ) := by
  have hx : 0 ≤ 1 + x := by linarith
  have h : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        1 + ((Nat.succ m : ℕ) : ℝ) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := by
          rw [Nat.cast_succ]
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith [mul_nonneg hm (sq_nonneg x)]
        _ ≤ (1 + x) ^ m * (1 + x) :=
          mul_le_mul_of_nonneg_right ih hx
        _ = (1 + x) ^ Nat.succ m := by
          rw [pow_succ]
  exact h n