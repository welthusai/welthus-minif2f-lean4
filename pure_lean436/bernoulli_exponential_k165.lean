theorem bernoulli_exponential_k165 (n : Nat) : 1 + 165 * n <= 166 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 166 ^ m := Nat.one_le_pow m 166 (by decide)
    rw [Nat.pow_succ]
    omega
