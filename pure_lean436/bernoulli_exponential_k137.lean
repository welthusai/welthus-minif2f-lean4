theorem bernoulli_exponential_k137 (n : Nat) : 1 + 137 * n <= 138 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 138 ^ m := Nat.one_le_pow m 138 (by decide)
    rw [Nat.pow_succ]
    omega
