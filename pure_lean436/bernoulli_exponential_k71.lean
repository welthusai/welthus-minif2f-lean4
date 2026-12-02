theorem bernoulli_exponential_k71 (n : Nat) : 1 + 71 * n <= 72 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 72 ^ m := Nat.one_le_pow m 72 (by decide)
    rw [Nat.pow_succ]
    omega
