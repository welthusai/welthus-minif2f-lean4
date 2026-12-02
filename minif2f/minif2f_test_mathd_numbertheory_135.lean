import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_135
  (n A B C : ℕ)
  (h₀ : n = 3^17 + 3^10)
  (h₁ : 11 ∣ (n + 1))
  (h₂ : [A,B,C].Pairwise (·≠·))
  (h₃ : {A,B,C} ⊂ Finset.Icc 0 9)
  (h₄ : Odd A ∧ Odd C)
  (h₅ : ¬ 3 ∣ B)
  (h₆ : Nat.digits 10 n = [B,A,B,C,C,A,C,B,A]) :
  100 * A + 10 * B + C = 129 := by
  -- Compute n explicitly
  have hn : n = 129140163 + 59049 := by rw [h₀]; norm_num
  have hn' : n = 129199212 := by rw [hn]
  -- Verify digits of n
  have hdig : Nat.digits 10 129199212 = [2,1,2,9,9,1,9,2,1] := by decide
  rw [hn'] at h₆
  rw [hdig] at h₆
  -- From h₆: [B,A,B,C,C,A,C,B,A] = [2,1,2,9,9,1,9,2,1]
  simp only [List.cons.injEq, and_true] at h₆
  obtain ⟨hB1, hA, hB2, hC1, hC2, hA2, hC3, hB3, hA3⟩ := h₆
  -- So B = 2, A = 1, C = 9
  subst hA
  subst hB1
  subst hC1
  norm_num