import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12_2001_p9 (f : ℝ → ℝ) (h₀ : ∀ x > 0, ∀ y > 0, f (x * y) = f x / y) (h₁ : f 500 = 3) :
    f 600 = 5 / 2 := by
  have h600 : f 600 = f (500 * (600 / 500)) := by ring_nf
  rw [h600]
  have hpos500 : (500 : ℝ) > 0 := by norm_num
  have hpos : (600 / 500 : ℝ) > 0 := by norm_num
  rw [h₀ 500 hpos500 (600 / 500) hpos]
  rw [h₁]
  norm_num