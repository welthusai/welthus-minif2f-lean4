theorem bernoulli_exponential_k67 (n : Nat) : 1 + 67 * n <= 68 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 68 ^ m := Nat.one_le_pow m 68 (by decide)
    rw [Nat.pow_succ]
    omega
