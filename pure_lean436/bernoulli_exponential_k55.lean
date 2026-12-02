theorem bernoulli_exponential_k55 (n : Nat) : 1 + 55 * n <= 56 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 56 ^ m := Nat.one_le_pow m 56 (by decide)
    rw [Nat.pow_succ]
    omega
