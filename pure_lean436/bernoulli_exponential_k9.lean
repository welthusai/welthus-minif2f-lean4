theorem bernoulli_exponential_k9 (n : Nat) : 1 + 9 * n <= 10 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 10 ^ m := Nat.one_le_pow m 10 (by decide)
    rw [Nat.pow_succ]
    omega
