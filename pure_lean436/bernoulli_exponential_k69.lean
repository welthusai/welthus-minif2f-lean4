theorem bernoulli_exponential_k69 (n : Nat) : 1 + 69 * n <= 70 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 70 ^ m := Nat.one_le_pow m 70 (by decide)
    rw [Nat.pow_succ]
    omega
