import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2002_p7
  (a b c : ℕ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : b = a + 1)
  (h₂ : c = b + 1)
  (h₃ : a * b * c = 8 * (a + b + c)) :
  a^2 + (b^2 + c^2) = 77 := by
  have ha : 0 < a := h₀.1
  have hb : b = a + 1 := h₁
  have hc : c = a + 2 := by omega
  have h_eq : a * (a + 1) * (a + 2) = 24 * (a + 1) := by
    rw [hb, hc] at h₃
    have : a + (a + 1) + (a + 2) = 3 * a + 3 := by ring
    rw [this] at h₃
    nlinarith
  have h_div : a * (a + 2) = 24 := by
    have hpos : 0 < a + 1 := by omega
    have h1 : a * (a + 1) * (a + 2) = (a + 1) * (a * (a + 2)) := by ring
    have h2 : 24 * (a + 1) = (a + 1) * 24 := by ring
    rw [h1, h2] at h_eq
    exact Nat.eq_of_mul_eq_mul_left hpos h_eq
  have ha4 : a = 4 := by
    nlinarith
  subst ha4
  subst hb
  subst hc
  norm_num