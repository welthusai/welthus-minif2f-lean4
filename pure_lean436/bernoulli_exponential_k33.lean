theorem bernoulli_exponential_k33 (n : Nat) : 1 + 33 * n <= 34 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 34 ^ m := Nat.one_le_pow m 34 (by decide)
    rw [Nat.pow_succ]
    omega
