theorem bernoulli_exponential_k96 (n : Nat) : 1 + 96 * n <= 97 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 97 ^ m := Nat.one_le_pow m 97 (by decide)
    rw [Nat.pow_succ]
    omega
