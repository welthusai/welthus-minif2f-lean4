theorem bernoulli_exponential_k119 (n : Nat) : 1 + 119 * n <= 120 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 120 ^ m := Nat.one_le_pow m 120 (by decide)
    rw [Nat.pow_succ]
    omega
