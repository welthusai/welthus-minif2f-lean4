theorem bernoulli_exponential_k108 (n : Nat) : 1 + 108 * n <= 109 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 109 ^ m := Nat.one_le_pow m 109 (by decide)
    rw [Nat.pow_succ]
    omega
