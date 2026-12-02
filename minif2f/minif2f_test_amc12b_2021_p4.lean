import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2021_p4
  (m a : ℕ)
  (h₀ : 0 < m ∧ 0 < a)
  (h₁ : ↑m / ↑a = (3:ℝ) / 4) :
  (84 * ↑m + 70 * ↑a) / (↑m + ↑a) = (76:ℝ) := by
  have ha : (0 : ℝ) < ↑a := by exact_mod_cast h₀.2
  have hm : (0 : ℝ) < ↑m := by exact_mod_cast h₀.1
  have ha_ne : (↑a : ℝ) ≠ 0 := ne_of_gt ha
  have hma : (4 : ℝ) * ↑m = 3 * ↑a := by
    have h := (div_eq_iff ha_ne).mp h₁
    linear_combination 4 * h
  have hden : (↑m : ℝ) + ↑a ≠ 0 := ne_of_gt (add_pos hm ha)
  rw [div_eq_iff hden]
  linear_combination 2 * hma