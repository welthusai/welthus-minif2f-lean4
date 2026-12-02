import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_487
  (a b c d : ℝ)
  (h₀ : b = a^2)
  (h₁ : a + b = 1)
  (h₂ : d = c^2)
  (h₃ : c + d = 1)
  (h₄ : a ≠ c) :
  Real.sqrt ((a - c)^2 + (b - d)^2)= Real.sqrt 10 := by
  have ha : a^2 + a - 1 = 0 := by
    rw [h₀] at h₁
    linarith
  have hc : c^2 + c - 1 = 0 := by
    rw [h₂] at h₃
    linarith
  have hsum : a + c = -1 := by
    have h1 : a^2 + a - 1 = 0 := ha
    have h2 : c^2 + c - 1 = 0 := hc
    have h3 : (a - c) * (a + c + 1) = 0 := by
      nlinarith [h1, h2]
    have h4 : a - c ≠ 0 := sub_ne_zero.mpr h₄
    have h5 : a + c + 1 = 0 := by
      exact (mul_eq_zero.mp h3).resolve_left h4
    linarith
  have hprod : a * c = -1 := by
    have h1 : a^2 + a - 1 = 0 := ha
    have h2 : c^2 + c - 1 = 0 := hc
    have h3 : (a - c) * (a * c + 1) = 0 := by
      nlinarith [h1, h2]
    have h4 : a - c ≠ 0 := sub_ne_zero.mpr h₄
    have h5 : a * c + 1 = 0 := by
      exact (mul_eq_zero.mp h3).resolve_left h4
    linarith
  have hdiff_sq : (a - c)^2 = 5 := by
    have h1 : (a - c)^2 = (a + c)^2 - 4 * (a * c) := by ring
    rw [h1, hsum, hprod]
    norm_num
  have hb_d : b - d = -(a - c) := by
    rw [h₀, h₂]
    have : a^2 - c^2 = (a - c) * (a + c) := by ring
    rw [this, hsum]
    ring
  have hsum_sq : (a - c)^2 + (b - d)^2 = 10 := by
    rw [hb_d]
    have : (-(a - c))^2 = (a - c)^2 := by ring
    rw [this, hdiff_sq]
    norm_num
  rw [hsum_sq]