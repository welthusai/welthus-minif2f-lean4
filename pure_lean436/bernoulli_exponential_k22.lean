theorem bernoulli_exponential_k22 (n : Nat) : 1 + 22 * n <= 23 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 23 ^ m := Nat.one_le_pow m 23 (by decide)
    rw [Nat.pow_succ]
    omega
