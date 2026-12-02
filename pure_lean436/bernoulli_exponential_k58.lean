theorem bernoulli_exponential_k58 (n : Nat) : 1 + 58 * n <= 59 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 59 ^ m := Nat.one_le_pow m 59 (by decide)
    rw [Nat.pow_succ]
    omega
