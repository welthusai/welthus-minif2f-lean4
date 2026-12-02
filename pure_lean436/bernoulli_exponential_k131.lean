theorem bernoulli_exponential_k131 (n : Nat) : 1 + 131 * n <= 132 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 132 ^ m := Nat.one_le_pow m 132 (by decide)
    rw [Nat.pow_succ]
    omega
