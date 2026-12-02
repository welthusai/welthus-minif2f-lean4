theorem bernoulli_exponential_k72 (n : Nat) : 1 + 72 * n <= 73 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 73 ^ m := Nat.one_le_pow m 73 (by decide)
    rw [Nat.pow_succ]
    omega
