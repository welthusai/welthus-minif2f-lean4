import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem imo_1960_p2
  (x : ℝ)
  (h₀ : 0 ≤ 1 + 2 * x)
  (h₁ : (1 - Real.sqrt (1 + 2 * x))^2 ≠ 0)
  (h₂ : (4 * x^2) / (1 - Real.sqrt (1 + 2*x))^2 < 2*x + 9)
  (h₃ : x ≠ 0) :
  -(1 / 2) ≤ x ∧ x < 45 / 8 := by
  set t := Real.sqrt (1 + 2 * x) with ht_def
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t^2 = 1 + 2 * x := by
    rw [ht_def, Real.sq_sqrt h₀]
  have ht_ne_one : t ≠ 1 := by
    intro h
    apply h₁
    rw [h]
    ring
  have hx_eq : x = (t^2 - 1) / 2 := by
    field_simp
    linarith
  have hden : (1 - t)^2 ≠ 0 := by
    intro h
    apply h₁
    rw [ht_def]
    exact h
  have hden_pos : 0 < (1 - t)^2 := by
    apply lt_of_le_of_ne
    · positivity
    · exact Ne.symm hden
  have h4x2 : 4 * x^2 = (t^2 - 1)^2 := by
    rw [hx_eq]
    ring
  have ht_sub_ne : t - 1 ≠ 0 := by
    intro h
    apply ht_ne_one
    linarith
  have hkey : (t + 1)^2 < t^2 + 8 := by
    have h := h₂
    rw [h4x2] at h
    have hdiv : (t^2 - 1)^2 / (1 - t)^2 = (t + 1)^2 := by
      have h1t : (t^2 - 1) = (t - 1) * (t + 1) := by ring
      rw [h1t]
      have h1mt : (1 - t) = -(t - 1) := by ring
      rw [h1mt]
      have hsq : (-(t - 1))^2 = (t - 1)^2 := by ring
      rw [hsq]
      rw [mul_pow]
      have hsq2 : (t - 1)^2 ≠ 0 := by
        intro hh
        apply ht_sub_ne
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hh
      field_simp
    rw [hdiv] at h
    have h2x : 2 * x = t^2 - 1 := by linarith
    linarith
  have ht_lt : t < 7 / 2 := by
    nlinarith [hkey]
  constructor
  · rw [hx_eq]
    nlinarith [ht_nonneg, sq_nonneg t]
  · rw [hx_eq]
    nlinarith [ht_lt, ht_nonneg]