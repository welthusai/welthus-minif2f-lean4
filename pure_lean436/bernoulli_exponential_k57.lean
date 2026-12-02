theorem bernoulli_exponential_k57 (n : Nat) : 1 + 57 * n <= 58 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 58 ^ m := Nat.one_le_pow m 58 (by decide)
    rw [Nat.pow_succ]
    omega
