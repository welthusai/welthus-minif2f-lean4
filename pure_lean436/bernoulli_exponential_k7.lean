theorem bernoulli_exponential_k7 (n : Nat) : 1 + 7 * n <= 8 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 8 ^ m := Nat.one_le_pow m 8 (by decide)
    rw [Nat.pow_succ]
    omega
