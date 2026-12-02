theorem bernoulli_exponential_k167 (n : Nat) : 1 + 167 * n <= 168 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 168 ^ m := Nat.one_le_pow m 168 (by decide)
    rw [Nat.pow_succ]
    omega
