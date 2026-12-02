theorem bernoulli_exponential_k19 (n : Nat) : 1 + 19 * n <= 20 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 20 ^ m := Nat.one_le_pow m 20 (by decide)
    rw [Nat.pow_succ]
    omega
