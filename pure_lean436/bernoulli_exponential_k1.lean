theorem bernoulli_exponential_k1 (n : Nat) : 1 + 1 * n <= 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.pow_succ]
    omega
