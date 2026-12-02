theorem bernoulli_exponential_k28 (n : Nat) : 1 + 28 * n <= 29 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 29 ^ m := Nat.one_le_pow m 29 (by decide)
    rw [Nat.pow_succ]
    omega
