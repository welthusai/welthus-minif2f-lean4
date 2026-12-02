import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2020_p7
  (a : ℕ → ℕ)
  (h₀ : (a 0)^3 = 1)
  (h₁ : (a 1)^3 = 8)
  (h₂ : (a 2)^3 = 27)
  (h₃ : (a 3)^3 = 64)
  (h₄ : (a 4)^3 = 125)
  (h₅ : (a 5)^3 = 216)
  (h₆ : (a 6)^3 = 343) :
  ∑ k ∈ Finset.range 7, (6 * (a k)^2) - ↑(2 * ∑ k ∈ Finset.range 6, (a k)^2) = 658 := by
  have cube_inj : Function.Injective (fun n : ℕ => n ^ 3) := by
    intro x y h
    exact Nat.pow_left_injective (n := 3) (by norm_num) h
  have ha0 : a 0 = 1 := by
    apply cube_inj
    simpa using h₀
  have ha1 : a 1 = 2 := by
    apply cube_inj
    simpa using h₁
  have ha2 : a 2 = 3 := by
    apply cube_inj
    simpa using h₂
  have ha3 : a 3 = 4 := by
    apply cube_inj
    simpa using h₃
  have ha4 : a 4 = 5 := by
    apply cube_inj
    simpa using h₄
  have ha5 : a 5 = 6 := by
    apply cube_inj
    simpa using h₅
  have ha6 : a 6 = 7 := by
    apply cube_inj
    simpa using h₆
  norm_num [Finset.sum_range_succ, ha0, ha1, ha2, ha3, ha4, ha5, ha6]