import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_apbon2pownleqapownpbpowon2
  (a b : ℝ)
  (n : ℕ)
  (h₀ : 0 < a ∧ 0 < b)
  (h₁ : 0 < n) :
  ((a + b) / 2)^n ≤ (a^n + b^n) / 2 := by
  have h := (convexOn_pow n).2
    (show a ∈ Set.Ici (0 : ℝ) from h₀.1.le)
    (show b ∈ Set.Ici (0 : ℝ) from h₀.2.le)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  calc
    ((a + b) / 2)^n = ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)^n := by
      apply congrArg (fun x : ℝ => x ^ n)
      simp only [smul_eq_mul]
      ring
    _ ≤ (1 / 2 : ℝ) • a^n + (1 / 2 : ℝ) • b^n := h
    _ = (a^n + b^n) / 2 := by
      simp only [smul_eq_mul]
      ring