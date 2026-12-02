theorem bernoulli_exponential_k75 (n : Nat) : 1 + 75 * n <= 76 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 76 ^ m := Nat.one_le_pow m 76 (by decide)
    rw [Nat.pow_succ]
    omega
