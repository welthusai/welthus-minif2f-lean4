import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12b_2002_p4
  (n : ℕ)
  (h₀ : 0 < n)
  (h₁ : ((1 / 2 + 1 / 3 + 1 / 7 + 1 / n) : ℚ).den = 1) :
  n = 42 := by
  have hn : 0 < (n : ℚ) := by exact_mod_cast h₀
  have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hn
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast h₀
  let q : ℚ := 1 / 2 + 1 / 3 + 1 / 7 + 1 / n
  have hq_den : q.den = 1 := by
    simpa [q] using h₁
  have hq_num : (q.num : ℚ) = q := by
    have h := Rat.num_div_den q
    rw [hq_den, Nat.cast_one, div_one] at h
    exact h
  have hterm_pos : (0 : ℚ) < 1 / n := by positivity
  have hq_pos : 0 < q := by
    dsimp [q]
    have h : (0 : ℚ) < 1 / 2 + 1 / 3 + 1 / 7 := by norm_num
    linarith
  have hterm_le : (1 : ℚ) / n ≤ 1 := by
    calc
      (1 : ℚ) / n ≤ 1 / 1 := by gcongr
      _ = 1 := by norm_num
  have hq_lt_two : q < 2 := by
    dsimp [q]
    have h : (1 / 2 + 1 / 3 + 1 / 7 : ℚ) = 41 / 42 := by norm_num
    rw [h]
    linarith
  have hz_pos : 0 < q.num := by
    have h : (0 : ℚ) < (q.num : ℚ) := by
      rw [hq_num]
      exact hq_pos
    exact_mod_cast h
  have hz_lt_two : q.num < 2 := by
    have h : (q.num : ℚ) < 2 := by
      rw [hq_num]
      exact hq_lt_two
    exact_mod_cast h
  have hz : q.num = 1 := by omega
  have hq_one : q = 1 := by
    rw [← hq_num, hz]
    norm_num
  have hq_one' : (41 : ℚ) / 42 + 1 / n = 1 := by
    have h : q = (41 : ℚ) / 42 + 1 / n := by
      dsimp [q]
      norm_num
    rwa [h] at hq_one
  have hinv : (1 : ℚ) / n = 1 / 42 := by
    linarith
  have hn_eq : (n : ℚ) = 42 := by
    have h := (div_eq_div_iff hn0 (by norm_num : (42 : ℚ) ≠ 0)).mp hinv
    linarith
  exact_mod_cast hn_eq