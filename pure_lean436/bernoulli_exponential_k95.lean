theorem bernoulli_exponential_k95 (n : Nat) : 1 + 95 * n <= 96 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 96 ^ m := Nat.one_le_pow m 96 (by decide)
    rw [Nat.pow_succ]
    omega
