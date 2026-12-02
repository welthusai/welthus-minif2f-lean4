theorem bernoulli_exponential_k115 (n : Nat) : 1 + 115 * n <= 116 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 116 ^ m := Nat.one_le_pow m 116 (by decide)
    rw [Nat.pow_succ]
    omega
