theorem bernoulli_exponential_k35 (n : Nat) : 1 + 35 * n <= 36 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 36 ^ m := Nat.one_le_pow m 36 (by decide)
    rw [Nat.pow_succ]
    omega
