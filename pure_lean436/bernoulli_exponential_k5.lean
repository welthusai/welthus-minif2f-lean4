theorem bernoulli_exponential_k5 (n : Nat) : 1 + 5 * n <= 6 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 6 ^ m := Nat.one_le_pow m 6 (by decide)
    rw [Nat.pow_succ]
    omega
