import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem aime_1988_p4 (n : ℕ) (a : ℕ → ℝ) (h₀ : ∀ n, abs (a n) < 1)
  (h₁ : (∑ k ∈ Finset.range n, abs (a k)) = 19 + abs (∑ k ∈ Finset.range n, a k)) : 20 ≤ n := by
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    norm_num at h₁
  have h₁₉ : (19 : ℝ) ≤ ∑ k ∈ Finset.range n, abs (a k) := by
    rw [h₁]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hlt : (∑ k ∈ Finset.range n, abs (a k)) < (n : ℝ) := by
    calc
      (∑ k ∈ Finset.range n, abs (a k)) < ∑ k ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨0, Finset.mem_range.mpr hn⟩
        · intro k hk
          exact h₀ k
      _ = (n : ℝ) := by simp
  have h₁₉n : (19 : ℝ) < (n : ℝ) := lt_of_le_of_lt h₁₉ hlt
  have hnat : 19 < n := by exact_mod_cast h₁₉n
  omega