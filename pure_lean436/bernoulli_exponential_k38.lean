theorem bernoulli_exponential_k38 (n : Nat) : 1 + 38 * n <= 39 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 39 ^ m := Nat.one_le_pow m 39 (by decide)
    rw [Nat.pow_succ]
    omega
