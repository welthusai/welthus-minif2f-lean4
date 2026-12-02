theorem bernoulli_exponential_k73 (n : Nat) : 1 + 73 * n <= 74 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 74 ^ m := Nat.one_le_pow m 74 (by decide)
    rw [Nat.pow_succ]
    omega
