theorem bernoulli_exponential_k138 (n : Nat) : 1 + 138 * n <= 139 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 139 ^ m := Nat.one_le_pow m 139 (by decide)
    rw [Nat.pow_succ]
    omega
