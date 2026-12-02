import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_amgm_sumasqdivbsqgeqsumbdiva (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) :
  a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 ≥ b / a + c / b + a / c := by
  rcases h₀ with ⟨ha, hb, hc⟩
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc0 : c ≠ 0 := ne_of_gt hc
  have h₁ : b / a = (b / c) * (c / a) := by
    field_simp [ha0, hb0, hc0]
    <;> ring
  have h₂ : c / b = (a / b) * (c / a) := by
    field_simp [ha0, hb0, hc0]
    <;> ring
  have h₃ : a / c = (a / b) * (b / c) := by
    field_simp [ha0, hb0, hc0]
    <;> ring
  have hleft :
      a ^ 2 / b ^ 2 + b ^ 2 / c ^ 2 + c ^ 2 / a ^ 2 =
        (a / b) ^ 2 + (b / c) ^ 2 + (c / a) ^ 2 := by
    simp only [div_pow]
  rw [hleft, h₁, h₂, h₃]
  nlinarith [sq_nonneg (a / b - b / c), sq_nonneg (b / c - c / a),
    sq_nonneg (c / a - a / b)]