theorem bernoulli_exponential_k116 (n : Nat) : 1 + 116 * n <= 117 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 117 ^ m := Nat.one_le_pow m 117 (by decide)
    rw [Nat.pow_succ]
    omega
