import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1990_p15
  (a b x y : ℝ)
  (h₀ : a * x + b * y = 3)
  (h₁ : a * x^2 + b * y^2 = 7)
  (h₂ : a * x^3 + b * y^3 = 16)
  (h₃ : a * x^4 + b * y^4 = 42) :
  a * x^5 + b * y^5 = 20 := by
  -- Let p = x + y, q = x * y
  set p : ℝ := x + y
  set q : ℝ := x * y
  -- Recurrence: S_n = p * S_{n-1} - q * S_{n-2}
  have rec3 : a * x^3 + b * y^3 = p * (a * x^2 + b * y^2) - q * (a * x + b * y) := by
    simp [p, q]; ring
  have rec4 : a * x^4 + b * y^4 = p * (a * x^3 + b * y^3) - q * (a * x^2 + b * y^2) := by
    simp [p, q]; ring
  have rec5 : a * x^5 + b * y^5 = p * (a * x^4 + b * y^4) - q * (a * x^3 + b * y^3) := by
    simp [p, q]; ring
  -- Substitute known values
  rw [h₂, h₁, h₀] at rec3
  rw [h₃, h₂, h₁] at rec4
  -- Now rec3: 16 = p * 7 - q * 3
  -- rec4: 42 = p * 16 - q * 7
  -- Solve for p and q
  have hp : p = -14 := by
    linarith [rec3, rec4]
  have hq : q = -38 := by
    linarith [rec3, rec4]
  -- Compute S5
  rw [rec5, h₃, h₂, hp, hq]
  norm_num