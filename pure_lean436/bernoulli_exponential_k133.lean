theorem bernoulli_exponential_k133 (n : Nat) : 1 + 133 * n <= 134 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 134 ^ m := Nat.one_le_pow m 134 (by decide)
    rw [Nat.pow_succ]
    omega
