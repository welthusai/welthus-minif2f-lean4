theorem bernoulli_exponential_k78 (n : Nat) : 1 + 78 * n <= 79 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 79 ^ m := Nat.one_le_pow m 79 (by decide)
    rw [Nat.pow_succ]
    omega
