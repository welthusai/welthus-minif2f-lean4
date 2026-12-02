theorem bernoulli_exponential_k158 (n : Nat) : 1 + 158 * n <= 159 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 159 ^ m := Nat.one_le_pow m 159 (by decide)
    rw [Nat.pow_succ]
    omega
