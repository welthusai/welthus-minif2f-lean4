theorem bernoulli_exponential_k135 (n : Nat) : 1 + 135 * n <= 136 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 136 ^ m := Nat.one_le_pow m 136 (by decide)
    rw [Nat.pow_succ]
    omega
