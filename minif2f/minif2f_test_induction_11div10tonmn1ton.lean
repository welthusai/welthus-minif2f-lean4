import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem induction_11div10tonmn1ton
  (n : ℕ) :
  11 ∣ (10^n - (-1 : ℤ)^n) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    have h : (10 : ℤ)^(n+1) - (-1 : ℤ)^(n+1)
        = 10 * (10^n - (-1 : ℤ)^n) + 11 * (-1 : ℤ)^n := by
      rw [pow_succ, pow_succ]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih 10)
      (dvd_mul_of_dvd_left (dvd_refl 11) ((-1 : ℤ)^n))