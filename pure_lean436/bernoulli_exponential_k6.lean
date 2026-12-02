theorem bernoulli_exponential_k6 (n : Nat) : 1 + 6 * n <= 7 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 7 ^ m := Nat.one_le_pow m 7 (by decide)
    rw [Nat.pow_succ]
    omega
