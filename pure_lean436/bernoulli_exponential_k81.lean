theorem bernoulli_exponential_k81 (n : Nat) : 1 + 81 * n <= 82 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 82 ^ m := Nat.one_le_pow m 82 (by decide)
    rw [Nat.pow_succ]
    omega
