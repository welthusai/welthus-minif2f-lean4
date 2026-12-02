theorem bernoulli_exponential_k94 (n : Nat) : 1 + 94 * n <= 95 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 95 ^ m := Nat.one_le_pow m 95 (by decide)
    rw [Nat.pow_succ]
    omega
