import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_156
  (x y : ℝ)
  (f g : ℝ → ℝ)
  (h₀ : ∀t, f t = t^4)
  (h₁ : ∀t, g t = 5 * t^2 - 6)
  (h₂ : f x = g x)
  (h₃ : f y = g y)
  (h₄ : x^2 < y^2) :
  y^2 - x^2 = 1 := by
  have hx' : x ^ 4 = 5 * x ^ 2 - 6 := by
    calc
      x ^ 4 = f x := (h₀ x).symm
      _ = g x := h₂
      _ = 5 * x ^ 2 - 6 := h₁ x
  have hy' : y ^ 4 = 5 * y ^ 2 - 6 := by
    calc
      y ^ 4 = f y := (h₀ y).symm
      _ = g y := h₃
      _ = 5 * y ^ 2 - 6 := h₁ y
  have hx : x ^ 2 = 2 ∨ x ^ 2 = 3 := by
    have hfac : (x ^ 2 - 2) * (x ^ 2 - 3) = 0 := by
      calc
        (x ^ 2 - 2) * (x ^ 2 - 3) = x ^ 4 - 5 * x ^ 2 + 6 := by ring
        _ = 0 := by linarith [hx']
    rcases mul_eq_zero.mp hfac with h | h
    · left
      linarith
    · right
      linarith
  have hy : y ^ 2 = 2 ∨ y ^ 2 = 3 := by
    have hfac : (y ^ 2 - 2) * (y ^ 2 - 3) = 0 := by
      calc
        (y ^ 2 - 2) * (y ^ 2 - 3) = y ^ 4 - 5 * y ^ 2 + 6 := by ring
        _ = 0 := by linarith [hy']
    rcases mul_eq_zero.mp hfac with h | h
    · left
      linarith
    · right
      linarith
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> nlinarith