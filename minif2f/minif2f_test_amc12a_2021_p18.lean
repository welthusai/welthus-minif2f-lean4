import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2021_p18
  (f : ℚ → ℝ)
  (h₀ : ∀x>0, ∀y>0, f (x * y) = f x + f y)
  (h₁ : ∀p, Nat.Prime p → f p = p) :
  f (25 / 11) < 0 := by
  have h5 : f (5 : ℚ) = 5 := by
    apply h₁
    norm_num
  have h11 : f (11 : ℚ) = 11 := by
    apply h₁
    norm_num
  have h25 : f (25 : ℚ) = 10 := by
    have h25' : (25 : ℚ) = 5 * 5 := by norm_num
    rw [h25']
    have h5pos : (5 : ℚ) > 0 := by norm_num
    rw [h₀ 5 h5pos 5 h5pos]
    rw [h5]
    norm_num
  have h_eq : f (25 / 11) = f 25 - f 11 := by
    have h11pos : (11 : ℚ) > 0 := by norm_num
    have h25pos : (25 : ℚ) > 0 := by norm_num
    have hdiv : (25 / 11 : ℚ) * 11 = 25 := by norm_num
    have := h₀ (25 / 11) (by positivity) 11 h11pos
    rw [hdiv] at this
    linarith
  rw [h_eq, h25, h11]
  norm_num