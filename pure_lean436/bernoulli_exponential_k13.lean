theorem bernoulli_exponential_k13 (n : Nat) : 1 + 13 * n <= 14 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 14 ^ m := Nat.one_le_pow m 14 (by decide)
    rw [Nat.pow_succ]
    omega
