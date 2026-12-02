theorem bernoulli_exponential_k53 (n : Nat) : 1 + 53 * n <= 54 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 54 ^ m := Nat.one_le_pow m 54 (by decide)
    rw [Nat.pow_succ]
    omega
