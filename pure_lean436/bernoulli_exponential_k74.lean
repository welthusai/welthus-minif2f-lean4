theorem bernoulli_exponential_k74 (n : Nat) : 1 + 74 * n <= 75 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 75 ^ m := Nat.one_le_pow m 75 (by decide)
    rw [Nat.pow_succ]
    omega
