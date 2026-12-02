theorem bernoulli_exponential_k127 (n : Nat) : 1 + 127 * n <= 128 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 128 ^ m := Nat.one_le_pow m 128 (by decide)
    rw [Nat.pow_succ]
    omega
