import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem algebra_ineq_nto1onlt2m1on
  (n : ℕ) :
  (n : ℝ) ^ (1 / n : ℝ) ≤ 2 - 1 / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 2 - 1 / n := by
      rw [sub_pos, div_lt_iff₀ hn']
      linarith
    have hbase : (1 : ℝ) ≤ 2 - 1 / n := by
      have h1 : (1 : ℝ) / n ≤ 1 := by
        rw [div_le_iff₀ hn']
        linarith
      linarith
    have hbern : (n : ℝ) ≤ (2 - 1 / n) ^ n := by
      have hx : (-2 : ℝ) ≤ 1 - 1 / n := by
        have h1 : (1 : ℝ) / n ≤ 1 := by
          rw [div_le_iff₀ hn']
          linarith
        linarith
      have hb := one_add_mul_le_pow hx n
      have heq : (2 - 1 / n : ℝ) = 1 + (1 - 1 / n) := by ring
      rw [heq]
      have hcalc : (1 : ℝ) + (n : ℝ) * (1 - 1 / n) = n := by
        field_simp
        ring
      linarith
    have hroot : (n : ℝ) ^ (1 / n : ℝ) ≤ ((2 - 1 / n) ^ n : ℝ) ^ (1 / n : ℝ) := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg n) hbern
      positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)] at hroot
    have hsimp : (n : ℝ) * (1 / n : ℝ) = 1 := by
      field_simp
    rw [hsimp, Real.rpow_one] at hroot
    exact hroot