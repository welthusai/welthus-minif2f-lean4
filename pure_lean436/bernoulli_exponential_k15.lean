theorem bernoulli_exponential_k15 (n : Nat) : 1 + 15 * n <= 16 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 16 ^ m := Nat.one_le_pow m 16 (by decide)
    rw [Nat.pow_succ]
    omega
