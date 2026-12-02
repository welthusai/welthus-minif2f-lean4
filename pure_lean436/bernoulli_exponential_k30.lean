theorem bernoulli_exponential_k30 (n : Nat) : 1 + 30 * n <= 31 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 31 ^ m := Nat.one_le_pow m 31 (by decide)
    rw [Nat.pow_succ]
    omega
