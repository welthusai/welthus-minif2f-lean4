theorem bernoulli_exponential_k141 (n : Nat) : 1 + 141 * n <= 142 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 142 ^ m := Nat.one_le_pow m 142 (by decide)
    rw [Nat.pow_succ]
    omega
