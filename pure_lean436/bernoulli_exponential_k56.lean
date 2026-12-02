theorem bernoulli_exponential_k56 (n : Nat) : 1 + 56 * n <= 57 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 57 ^ m := Nat.one_le_pow m 57 (by decide)
    rw [Nat.pow_succ]
    omega
