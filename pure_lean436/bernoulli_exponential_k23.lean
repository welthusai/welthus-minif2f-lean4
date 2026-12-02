theorem bernoulli_exponential_k23 (n : Nat) : 1 + 23 * n <= 24 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 24 ^ m := Nat.one_le_pow m 24 (by decide)
    rw [Nat.pow_succ]
    omega
