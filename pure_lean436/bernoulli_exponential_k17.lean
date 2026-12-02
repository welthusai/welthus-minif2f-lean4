theorem bernoulli_exponential_k17 (n : Nat) : 1 + 17 * n <= 18 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 18 ^ m := Nat.one_le_pow m 18 (by decide)
    rw [Nat.pow_succ]
    omega
