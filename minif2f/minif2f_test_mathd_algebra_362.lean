import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_362
  (a b : ℝ)
  (h₀ : a^2 * b^3 = 32 / 27)
  (h₁ : a / b^3 = 27 / 4) :
  a + b = 8 / 3 := by
  have hb3 : b^3 ≠ 0 := by
    intro h
    rw [h] at h₁
    norm_num at h₁
  have ha : a = (27 / 4) * b^3 := by
    exact (div_eq_iff hb3).mp h₁
  have hb9 : b^9 = (2 / 3 : ℝ)^9 := by
    rw [ha] at h₀
    have h₀' : (729 / 16 : ℝ) * b^9 = 32 / 27 := by
      calc
        (729 / 16 : ℝ) * b^9 = ((27 / 4 : ℝ) * b^3)^2 * b^3 := by ring
        _ = 32 / 27 := h₀
    calc
      b^9 = (16 / 729 : ℝ) * ((729 / 16 : ℝ) * b^9) := by ring
      _ = (16 / 729 : ℝ) * (32 / 27) := by rw [h₀']
      _ = (2 / 3 : ℝ)^9 := by norm_num
  have hb : b = 2 / 3 := by
    have hodd : Odd 9 := by norm_num
    exact hodd.pow_injective hb9
  have ha2 : a = 2 := by
    rw [hb] at ha
    norm_num at ha
    exact ha
  rw [ha2, hb]
  norm_num