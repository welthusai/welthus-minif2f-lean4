theorem bernoulli_exponential_k70 (n : Nat) : 1 + 70 * n <= 71 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 71 ^ m := Nat.one_le_pow m 71 (by decide)
    rw [Nat.pow_succ]
    omega
