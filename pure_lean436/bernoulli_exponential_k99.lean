theorem bernoulli_exponential_k99 (n : Nat) : 1 + 99 * n <= 100 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 100 ^ m := Nat.one_le_pow m 100 (by decide)
    rw [Nat.pow_succ]
    omega
