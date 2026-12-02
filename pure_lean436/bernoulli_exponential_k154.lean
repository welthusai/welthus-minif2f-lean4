theorem bernoulli_exponential_k154 (n : Nat) : 1 + 154 * n <= 155 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 155 ^ m := Nat.one_le_pow m 155 (by decide)
    rw [Nat.pow_succ]
    omega
