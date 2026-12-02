import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem imo_1964_p2
  (a b c : ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : c < a + b)
  (h₂ : b < a + c)
  (h₃ : a < b + c) :
  a^2 * (b + c - a) + b^2 * (c + a - b) + c^2 * (a + b - c) ≤ 3 * a * b * c := by
  have ha : 0 < a := h₀.1
  have hb : 0 < b := h₀.2.1
  have hc : 0 < c := h₀.2.2
  have hx : 0 < b + c - a := by linarith
  have hy : 0 < c + a - b := by linarith
  have hz : 0 < a + b - c := by linarith
  set x : ℝ := b + c - a
  set y : ℝ := c + a - b
  set z : ℝ := a + b - c
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hz' : 0 < z := hz
  have ha' : a = (y + z) / 2 := by
    simp [x, y, z]
    ring
  have hb' : b = (z + x) / 2 := by
    simp [x, y, z]
    ring
  have hc' : c = (x + y) / 2 := by
    simp [x, y, z]
    ring
  have hmain :
      3 * a * b * c - (a^2 * (b + c - a) + b^2 * (c + a - b) + c^2 * (a + b - c))
        = ((x - y)^2 * z + (y - z)^2 * x + (z - x)^2 * y) / 8 := by
    rw [ha', hb', hc']
    simp [x, y, z]
    ring
  have hnonneg : 0 ≤ ((x - y)^2 * z + (y - z)^2 * x + (z - x)^2 * y) / 8 := by
    positivity
  linarith