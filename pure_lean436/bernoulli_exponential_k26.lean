theorem bernoulli_exponential_k26 (n : Nat) : 1 + 26 * n <= 27 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 27 ^ m := Nat.one_le_pow m 27 (by decide)
    rw [Nat.pow_succ]
    omega
