theorem bernoulli_exponential_k105 (n : Nat) : 1 + 105 * n <= 106 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 106 ^ m := Nat.one_le_pow m 106 (by decide)
    rw [Nat.pow_succ]
    omega
