import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem amc12a_2021_p9 :
  ∏ k ∈ Finset.range 7, (2^(2^k) + 3^(2^k)) = 3^128 - 2^128 := by first | omega | norm_num | decide | ring | linarith | nlinarith | positivity | simp_all | aesop | (norm_num [Finset.sum_range_succ]; try omega) | (field_simp; ring) | (field_simp; linarith) | (ring_nf; norm_num)