theorem bernoulli_exponential_k85 (n : Nat) : 1 + 85 * n <= 86 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 86 ^ m := Nat.one_le_pow m 86 (by decide)
    rw [Nat.pow_succ]
    omega
