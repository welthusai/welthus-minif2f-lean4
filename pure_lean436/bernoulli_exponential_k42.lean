theorem bernoulli_exponential_k42 (n : Nat) : 1 + 42 * n <= 43 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 43 ^ m := Nat.one_le_pow m 43 (by decide)
    rw [Nat.pow_succ]
    omega
