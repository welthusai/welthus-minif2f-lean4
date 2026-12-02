theorem bernoulli_exponential_k4 (n : Nat) : 1 + 4 * n <= 5 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 5 ^ m := Nat.one_le_pow m 5 (by decide)
    rw [Nat.pow_succ]
    omega
