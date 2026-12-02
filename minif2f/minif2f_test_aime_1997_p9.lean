import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1997_p9
  (a : ℝ)
  (h₀ : 0 < a)
  (h₁ : 1 / a - Int.floor (1 / a) = a^2 - Int.floor (a^2))
  (h₂ : 2 < a^2)
  (h₃ : a^2 < 3) :
  a^12 - 144 * (1 / a) = 233 := by
  have hfloor2 : Int.floor (a^2) = 2 := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  have ha_gt1 : (1:ℝ) < a := by nlinarith
  have h_inv_lt1 : 1 / a < 1 := by
    rw [div_lt_one h₀]; linarith
  have h_inv_pos : 0 < 1 / a := by positivity
  have hfloor_inv : Int.floor (1 / a) = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  rw [hfloor2, hfloor_inv] at h₁
  have h_eq : 1 / a = a^2 - 2 := by linarith
  have h_cubic : a^3 = 2 * a + 1 := by
    have h1 : 1 = a * (a^2 - 2) := by
      rw [← h_eq]; field_simp
    nlinarith
  have h_quad : a^2 = a + 1 := by
    have hfac : a^3 - 2*a - 1 = (a+1)*(a^2 - a - 1) := by ring
    have hzero : a^3 - 2*a - 1 = 0 := by linarith
    rw [hfac] at hzero
    have ha1 : a + 1 ≠ 0 := by positivity
    have := mul_eq_zero.mp hzero
    rcases this with h | h
    · linarith
    · linarith
  have h_a6 : a^6 = 4*a^2 + 4*a + 1 := by
    have : a^6 = (a^3)^2 := by ring
    rw [this, h_cubic]; ring
  have h_a12 : a^12 = 56*a^2 + 88*a + 33 := by
    have : a^12 = (a^6)^2 := by ring
    rw [this, h_a6]
    nlinarith [h_quad, sq_nonneg a]
  have h_inv : 1 / a = a^2 - 2 := h_eq
  rw [h_a12, h_inv]
  nlinarith [h_quad]