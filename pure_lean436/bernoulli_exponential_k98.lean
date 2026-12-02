theorem bernoulli_exponential_k98 (n : Nat) : 1 + 98 * n <= 99 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 99 ^ m := Nat.one_le_pow m 99 (by decide)
    rw [Nat.pow_succ]
    omega
