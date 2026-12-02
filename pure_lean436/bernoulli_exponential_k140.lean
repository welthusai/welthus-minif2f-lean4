theorem bernoulli_exponential_k140 (n : Nat) : 1 + 140 * n <= 141 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 141 ^ m := Nat.one_le_pow m 141 (by decide)
    rw [Nat.pow_succ]
    omega
