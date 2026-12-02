import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_728 :
  (29^13 - 5^13) % 7 = 3 := by first | omega | norm_num | decide | ring | linarith | nlinarith | positivity | simp_all | aesop | (norm_num [Finset.sum_range_succ]; try omega) | (field_simp; ring) | (field_simp; linarith) | (ring_nf; norm_num)