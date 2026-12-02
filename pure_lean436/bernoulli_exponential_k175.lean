theorem bernoulli_exponential_k175 (n : Nat) : 1 + 175 * n <= 176 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 176 ^ m := Nat.one_le_pow m 176 (by decide)
    rw [Nat.pow_succ]
    omega
