theorem bernoulli_exponential_k129 (n : Nat) : 1 + 129 * n <= 130 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 130 ^ m := Nat.one_le_pow m 130 (by decide)
    rw [Nat.pow_succ]
    omega
