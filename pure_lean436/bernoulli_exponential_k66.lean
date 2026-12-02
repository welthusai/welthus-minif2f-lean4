theorem bernoulli_exponential_k66 (n : Nat) : 1 + 66 * n <= 67 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 67 ^ m := Nat.one_le_pow m 67 (by decide)
    rw [Nat.pow_succ]
    omega
