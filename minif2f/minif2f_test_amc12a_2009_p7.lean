import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2009_p7
  (x : ℝ)
  (n : ℕ)
  (a : ℕ → ℝ)
  (h₁ : ∀ m, a (m + 1) - a m = a (m + 2) - a (m + 1))
  (h₂ : a 1 = 2 * x - 3)
  (h₃ : a 2 = 5 * x - 11)
  (h₄ : a 3 = 3 * x + 1)
  (h₅ : a n = 2009) :
  n = 502 := by
  have hx : x = 4 := by
    have h := h₁ 1
    rw [h₂, h₃, h₄] at h
    linarith
  subst x

  have ha1 : a 1 = 5 := by
    rw [h₂]
    norm_num

  have ha2 : a 2 = 9 := by
    rw [h₃]
    norm_num

  have ha0 : a 0 = 1 := by
    have h := h₁ 0
    rw [ha1, ha2] at h
    linarith

  have hd : ∀ m : ℕ, a (m + 1) - a m = 4 := by
    intro m
    induction m with
    | zero =>
        rw [ha0, ha1]
        norm_num
    | succ k ih =>
        have hk := h₁ k
        linarith

  have han : ∀ m : ℕ, a m = 4 * (m : ℝ) + 1 := by
    intro m
    induction m with
    | zero =>
        simpa using ha0
    | succ k ih =>
        change a (k + 1) = 4 * ((k + 1 : ℕ) : ℝ) + 1
        have hstep : a (k + 1) = a k + 4 := by
          linarith [hd k]
        rw [hstep, ih]
        push_cast
        ring

  have hnformula := han n
  rw [h₅] at hnformula
  have hreal : (n : ℝ) = 502 := by
    linarith
  exact_mod_cast hreal