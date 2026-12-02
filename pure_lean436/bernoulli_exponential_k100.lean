theorem bernoulli_exponential_k100 (n : Nat) : 1 + 100 * n <= 101 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 101 ^ m := Nat.one_le_pow m 101 (by decide)
    rw [Nat.pow_succ]
    omega
