theorem bernoulli_exponential_k147 (n : Nat) : 1 + 147 * n <= 148 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 148 ^ m := Nat.one_le_pow m 148 (by decide)
    rw [Nat.pow_succ]
    omega
