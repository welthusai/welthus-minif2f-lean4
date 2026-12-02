import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_amgm_sumasqdivbgeqsuma
  (a b c d : ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) :
  a^2 / b + b^2 / c + c^2 / d + d^2 / a ≥ a + b + c + d := by
  rcases h₀ with ⟨ha, hb, hc, hd⟩
  have key (x y : ℝ) (hy : 0 < y) : 2 * x ≤ x ^ 2 / y + y := by
    have hy0 : y ≠ 0 := by linarith
    have h : 0 ≤ (x - y) ^ 2 / y :=
      div_nonneg (sq_nonneg (x - y)) hy.le
    have heq : (x - y) ^ 2 / y = x ^ 2 / y + y - 2 * x := by
      field_simp [hy0] <;> ring
    rw [heq] at h
    linarith
  have h₁ := key a b hb
  have h₂ := key b c hc
  have h₃ := key c d hd
  have h₄ := key d a ha
  linarith