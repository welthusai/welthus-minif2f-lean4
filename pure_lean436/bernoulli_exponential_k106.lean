theorem bernoulli_exponential_k106 (n : Nat) : 1 + 106 * n <= 107 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 107 ^ m := Nat.one_le_pow m 107 (by decide)
    rw [Nat.pow_succ]
    omega
