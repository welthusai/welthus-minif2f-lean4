theorem bernoulli_exponential_k160 (n : Nat) : 1 + 160 * n <= 161 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 161 ^ m := Nat.one_le_pow m 161 (by decide)
    rw [Nat.pow_succ]
    omega
