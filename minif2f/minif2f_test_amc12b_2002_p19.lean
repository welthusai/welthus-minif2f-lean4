import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2002_p19
  (a b c: ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : a * (b + c) = 152)
  (h₂ : b * (c + a) = 162)
  (h₃ : c * (a + b) = 170) :
  a * b * c = 720 := by
  have hab : a * b = 72 := by
    nlinarith [h₁, h₂, h₃]
  have hbc : b * c = 90 := by
    nlinarith [h₁, h₂, h₃]
  have hca : c * a = 80 := by
    nlinarith [h₁, h₂, h₃]
  have hpos : 0 < a * b * c :=
    mul_pos (mul_pos h₀.1 h₀.2.1) h₀.2.2
  have hsq : (a * b * c) ^ 2 = 720 ^ 2 := by
    calc
      (a * b * c) ^ 2 = (a * b) * (b * c) * (c * a) := by ring
      _ = 72 * 90 * 80 := by rw [hab, hbc, hca]
      _ = 720 ^ 2 := by norm_num
  have hfactor : (a * b * c - 720) * (a * b * c + 720) = 0 := by
    nlinarith [hsq]
  have hpos' : 0 < a * b * c + 720 := by linarith
  have hz : a * b * c - 720 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpos')
  linarith