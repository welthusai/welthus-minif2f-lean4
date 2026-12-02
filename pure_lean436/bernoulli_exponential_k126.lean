theorem bernoulli_exponential_k126 (n : Nat) : 1 + 126 * n <= 127 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 127 ^ m := Nat.one_le_pow m 127 (by decide)
    rw [Nat.pow_succ]
    omega
