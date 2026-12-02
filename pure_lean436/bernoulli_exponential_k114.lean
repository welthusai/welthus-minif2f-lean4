theorem bernoulli_exponential_k114 (n : Nat) : 1 + 114 * n <= 115 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 115 ^ m := Nat.one_le_pow m 115 (by decide)
    rw [Nat.pow_succ]
    omega
