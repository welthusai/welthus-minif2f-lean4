theorem bernoulli_exponential_k166 (n : Nat) : 1 + 166 * n <= 167 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 167 ^ m := Nat.one_le_pow m 167 (by decide)
    rw [Nat.pow_succ]
    omega
