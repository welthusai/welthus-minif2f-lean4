import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem induction_12dvd4expnp1p20
  (n : ℕ) :
  12 ∣ 4^(n+1) + 20 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hstep : 4 ^ (Nat.succ n + 1) + 20 =
          (4 ^ (n + 1) + 20) + 12 * 4 ^ n := by
        simp only [Nat.succ_eq_add_one, pow_succ]
        ring
      rw [hstep]
      exact dvd_add ih ⟨4 ^ n, rfl⟩