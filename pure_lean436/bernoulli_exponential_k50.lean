theorem bernoulli_exponential_k50 (n : Nat) : 1 + 50 * n <= 51 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 51 ^ m := Nat.one_le_pow m 51 (by decide)
    rw [Nat.pow_succ]
    omega
