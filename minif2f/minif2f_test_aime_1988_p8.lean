import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1988_p8
  (f : ℕ → ℕ → ℝ)
  (h₀ : ∀ x, 0 < x → f x x = x)
  (h₁ : ∀ x y, (0 < x ∧ 0 < y) → f x y = f y x)
  (h₂ : ∀ x y, (0 < x ∧ 0 < y) → (↑x + ↑y) * f x y = y * (f x (x + y))) :
  f 14 52 = 364 := by
  have h22 : f 2 2 = 2 := by
    have h := h₀ 2 (by norm_num)
    norm_num at h
    exact h
  have h24 : f 2 4 = 4 := by
    have h := h₂ 2 2 (by norm_num)
    norm_num at h
    nlinarith [h22, h]
  have h42 : f 4 2 = 4 := by
    have h := h₁ 2 4 (by norm_num)
    rw [← h]
    exact h24
  have h46 : f 4 6 = 12 := by
    have h := h₂ 4 2 (by norm_num)
    norm_num at h
    nlinarith [h42, h]
  have h64 : f 6 4 = 12 := by
    have h := h₁ 4 6 (by norm_num)
    rw [← h]
    exact h46
  have h4_10 : f 4 10 = 20 := by
    have h := h₂ 4 6 (by norm_num)
    norm_num at h
    nlinarith [h46, h]
  have h10_4 : f 10 4 = 20 := by
    have h := h₁ 4 10 (by norm_num)
    rw [← h]
    exact h4_10
  have h10_14 : f 10 14 = 70 := by
    have h := h₂ 10 4 (by norm_num)
    norm_num at h
    nlinarith [h10_4, h]
  have h14_10 : f 14 10 = 70 := by
    have h := h₁ 10 14 (by norm_num)
    rw [← h]
    exact h10_14
  have h14_24 : f 14 24 = 168 := by
    have h := h₂ 14 10 (by norm_num)
    norm_num at h
    nlinarith [h14_10, h]
  have h14_38 : f 14 38 = 266 := by
    have h := h₂ 14 24 (by norm_num)
    norm_num at h
    nlinarith [h14_24, h]
  have h14_52 : f 14 52 = 364 := by
    have h := h₂ 14 38 (by norm_num)
    norm_num at h
    nlinarith [h14_38, h]
  exact h14_52