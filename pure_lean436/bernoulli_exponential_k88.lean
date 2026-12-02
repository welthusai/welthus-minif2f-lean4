theorem bernoulli_exponential_k88 (n : Nat) : 1 + 88 * n <= 89 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 89 ^ m := Nat.one_le_pow m 89 (by decide)
    rw [Nat.pow_succ]
    omega
