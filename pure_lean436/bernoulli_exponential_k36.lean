theorem bernoulli_exponential_k36 (n : Nat) : 1 + 36 * n <= 37 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 37 ^ m := Nat.one_le_pow m 37 (by decide)
    rw [Nat.pow_succ]
    omega
