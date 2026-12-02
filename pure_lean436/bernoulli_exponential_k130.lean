theorem bernoulli_exponential_k130 (n : Nat) : 1 + 130 * n <= 131 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 131 ^ m := Nat.one_le_pow m 131 (by decide)
    rw [Nat.pow_succ]
    omega
