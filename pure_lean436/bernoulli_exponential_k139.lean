theorem bernoulli_exponential_k139 (n : Nat) : 1 + 139 * n <= 140 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 140 ^ m := Nat.one_le_pow m 140 (by decide)
    rw [Nat.pow_succ]
    omega
