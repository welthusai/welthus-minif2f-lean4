theorem bernoulli_exponential_k54 (n : Nat) : 1 + 54 * n <= 55 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 55 ^ m := Nat.one_le_pow m 55 (by decide)
    rw [Nat.pow_succ]
    omega
