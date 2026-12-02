theorem bernoulli_exponential_k29 (n : Nat) : 1 + 29 * n <= 30 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 30 ^ m := Nat.one_le_pow m 30 (by decide)
    rw [Nat.pow_succ]
    omega
