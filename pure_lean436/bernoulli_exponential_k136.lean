theorem bernoulli_exponential_k136 (n : Nat) : 1 + 136 * n <= 137 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 137 ^ m := Nat.one_le_pow m 137 (by decide)
    rw [Nat.pow_succ]
    omega
