theorem bernoulli_exponential_k92 (n : Nat) : 1 + 92 * n <= 93 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 93 ^ m := Nat.one_le_pow m 93 (by decide)
    rw [Nat.pow_succ]
    omega
