theorem bernoulli_exponential_k117 (n : Nat) : 1 + 117 * n <= 118 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 118 ^ m := Nat.one_le_pow m 118 (by decide)
    rw [Nat.pow_succ]
    omega
