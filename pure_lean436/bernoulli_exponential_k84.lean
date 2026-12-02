theorem bernoulli_exponential_k84 (n : Nat) : 1 + 84 * n <= 85 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 85 ^ m := Nat.one_le_pow m 85 (by decide)
    rw [Nat.pow_succ]
    omega
