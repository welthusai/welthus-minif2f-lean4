theorem bernoulli_exponential_k110 (n : Nat) : 1 + 110 * n <= 111 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 111 ^ m := Nat.one_le_pow m 111 (by decide)
    rw [Nat.pow_succ]
    omega
