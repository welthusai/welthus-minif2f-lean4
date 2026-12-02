theorem bernoulli_exponential_k89 (n : Nat) : 1 + 89 * n <= 90 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 90 ^ m := Nat.one_le_pow m 90 (by decide)
    rw [Nat.pow_succ]
    omega
