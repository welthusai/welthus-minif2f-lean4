import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_430
  (a b c : ℕ)
  (h₀ : 1 ≤ a ∧ a ≤ 9)
  (h₁ : 1 ≤ b ∧ b ≤ 9)
  (h₂ : 1 ≤ c ∧ c ≤ 9)
  (h₃ : a ≠ b)
  (h₄ : a ≠ c)
  (h₅ : b ≠ c)
  (h₆ : a + b = c)
  (h₇ : 10 * a + a - b = 2 * c)
  (h₈ : c * b = 10 * a + a + a) :
  a + b + c = 8 := by
  have ha1 : 1 ≤ a := h₀.1
  have ha9 : a ≤ 9 := h₀.2
  have hb1 : 1 ≤ b := h₁.1
  have hb9 : b ≤ 9 := h₁.2
  have hc1 : 1 ≤ c := h₂.1
  have hc9 : c ≤ 9 := h₂.2
  have hc : c = a + b := h₆.symm
  have h7' : 10 * a + a - b = 2 * (a + b) := by rw [← hc]; exact h₇
  have hb_eq : b = 3 * a := by omega
  have h8' : (a + b) * b = 10 * a + a + a := by rw [← hc]; exact h₈
  rw [hb_eq] at h8'
  have : (a + 3 * a) * (3 * a) = 12 * a := by linarith
  have ha_eq : a = 1 := by nlinarith
  have hb_eq' : b = 3 := by rw [ha_eq] at hb_eq; exact hb_eq
  have hc_eq : c = 4 := by rw [hc, ha_eq, hb_eq']
  rw [ha_eq, hb_eq', hc_eq]