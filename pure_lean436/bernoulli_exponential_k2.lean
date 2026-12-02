theorem bernoulli_exponential_k2 (n : Nat) : 1 + 2 * n <= 3 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 3 ^ m := Nat.one_le_pow m 3 (by decide)
    rw [Nat.pow_succ]
    omega
