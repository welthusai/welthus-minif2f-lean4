theorem bernoulli_exponential_k27 (n : Nat) : 1 + 27 * n <= 28 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 28 ^ m := Nat.one_le_pow m 28 (by decide)
    rw [Nat.pow_succ]
    omega
