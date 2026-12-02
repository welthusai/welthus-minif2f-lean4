theorem bernoulli_exponential_k62 (n : Nat) : 1 + 62 * n <= 63 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 63 ^ m := Nat.one_le_pow m 63 (by decide)
    rw [Nat.pow_succ]
    omega
