theorem bernoulli_exponential_k107 (n : Nat) : 1 + 107 * n <= 108 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 108 ^ m := Nat.one_le_pow m 108 (by decide)
    rw [Nat.pow_succ]
    omega
