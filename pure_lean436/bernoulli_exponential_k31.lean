theorem bernoulli_exponential_k31 (n : Nat) : 1 + 31 * n <= 32 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 32 ^ m := Nat.one_le_pow m 32 (by decide)
    rw [Nat.pow_succ]
    omega
