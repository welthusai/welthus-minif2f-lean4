import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1994_p3
  (f : ℤ → ℤ)
  (h0 : ∀ x, f x + f (x - 1) = x^2)
  (h1 : f 19 = 94) :
  f 94 % 1000 = 561 := by
  have hstep (x : ℤ) : f (x + 2) = f x + 2 * x + 3 := by
    have e1 := h0 (x + 2)
    have e2 := h0 (x + 1)
    rw [show x + 2 - 1 = x + 1 by ring] at e1
    rw [show x + 1 - 1 = x by ring] at e2
    linarith
  have h20 : f 20 = 306 := by
    have e := h0 20
    norm_num at e
    rw [h1] at e
    linarith
  have hformula (n : ℕ) :
      f (20 + 2 * (n : ℤ)) = 2 * (n : ℤ)^2 + 41 * (n : ℤ) + 306 := by
    induction n with
    | zero => simpa using h20
    | succ n ih =>
      have hs := hstep (20 + 2 * (n : ℤ))
      have earg : 20 + 2 * ((Nat.succ n : ℕ) : ℤ) = (20 + 2 * (n : ℤ)) + 2 := by
        push_cast
        ring
      rw [earg, hs, ih]
      push_cast
      ring
  have h94 := hformula 37
  norm_num at h94
  rw [h94]
  norm_num