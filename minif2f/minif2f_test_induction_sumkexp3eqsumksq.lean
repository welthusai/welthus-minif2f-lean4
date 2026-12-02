import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem induction_sumkexp3eqsumksq
  (n : ℕ) :
  ∑ k ∈ Finset.range n, k^3 = (∑ k ∈ Finset.range n, k)^2 := by
  have hsum (m : ℕ) :
      2 * (∑ k ∈ Finset.range m, k) + m = m * m := by
    induction m with
    | zero => simp
    | succ m ih =>
        simp only [Nat.succ_eq_add_one, Finset.sum_range_succ]
        calc
          2 * ((∑ k ∈ Finset.range m, k) + m) + (m + 1)
              = (2 * (∑ k ∈ Finset.range m, k) + m) + (2 * m + 1) := by
                ring
          _ = m * m + (2 * m + 1) := by rw [ih]
          _ = (m + 1) * (m + 1) := by ring
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, ih]
      have h := hsum n
      calc
        (∑ k ∈ Finset.range n, k) ^ 2 + n ^ 3
            = (∑ k ∈ Finset.range n, k) ^ 2 + n * (n * n) := by ring
        _ = (∑ k ∈ Finset.range n, k) ^ 2 +
              n * (2 * (∑ k ∈ Finset.range n, k) + n) := by rw [h]
        _ = ((∑ k ∈ Finset.range n, k) + n) ^ 2 := by ring