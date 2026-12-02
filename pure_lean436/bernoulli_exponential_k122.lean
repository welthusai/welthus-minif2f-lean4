theorem bernoulli_exponential_k122 (n : Nat) : 1 + 122 * n <= 123 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 123 ^ m := Nat.one_le_pow m 123 (by decide)
    rw [Nat.pow_succ]
    omega
