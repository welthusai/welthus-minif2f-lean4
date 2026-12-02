theorem bernoulli_exponential_k49 (n : Nat) : 1 + 49 * n <= 50 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 50 ^ m := Nat.one_le_pow m 50 (by decide)
    rw [Nat.pow_succ]
    omega
