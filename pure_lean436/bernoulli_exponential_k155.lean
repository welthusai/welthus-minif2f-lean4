theorem bernoulli_exponential_k155 (n : Nat) : 1 + 155 * n <= 156 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 156 ^ m := Nat.one_le_pow m 156 (by decide)
    rw [Nat.pow_succ]
    omega
