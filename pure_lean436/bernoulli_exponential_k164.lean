theorem bernoulli_exponential_k164 (n : Nat) : 1 + 164 * n <= 165 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 165 ^ m := Nat.one_le_pow m 165 (by decide)
    rw [Nat.pow_succ]
    omega
