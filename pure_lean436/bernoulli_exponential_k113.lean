theorem bernoulli_exponential_k113 (n : Nat) : 1 + 113 * n <= 114 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 114 ^ m := Nat.one_le_pow m 114 (by decide)
    rw [Nat.pow_succ]
    omega
