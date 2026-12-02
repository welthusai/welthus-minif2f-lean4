theorem bernoulli_exponential_k12 (n : Nat) : 1 + 12 * n <= 13 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 13 ^ m := Nat.one_le_pow m 13 (by decide)
    rw [Nat.pow_succ]
    omega
