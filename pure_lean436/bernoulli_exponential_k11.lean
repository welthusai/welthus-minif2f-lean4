theorem bernoulli_exponential_k11 (n : Nat) : 1 + 11 * n <= 12 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 12 ^ m := Nat.one_le_pow m 12 (by decide)
    rw [Nat.pow_succ]
    omega
