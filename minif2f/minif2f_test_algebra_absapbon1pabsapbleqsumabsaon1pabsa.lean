import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_absapbon1pabsapbleqsumabsaon1pabsa
  (a b : ℝ) :
  abs (a + b) / (1 + abs (a + b)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hab : 0 ≤ |a + b| := abs_nonneg (a + b)
  have h₁ : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h₂ : |a + b| / (1 + |a + b|) ≤ (|a| + |b|) / (1 + (|a| + |b|)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₃ : (|a| + |b|) / (1 + (|a| + |b|)) ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
    rw [div_add_div _ _ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy : 0 ≤ |a| * |b| := mul_nonneg ha hb
    have hxxy : 0 ≤ |a| * |a| * |b| := mul_nonneg (mul_nonneg ha ha) hb
    have hxyy : 0 ≤ |a| * |b| * |b| := mul_nonneg (mul_nonneg ha hb) hb
    nlinarith
  exact h₂.trans h₃