theorem bernoulli_exponential_k123 (n : Nat) : 1 + 123 * n <= 124 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 124 ^ m := Nat.one_le_pow m 124 (by decide)
    rw [Nat.pow_succ]
    omega
