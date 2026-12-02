theorem bernoulli_exponential_k134 (n : Nat) : 1 + 134 * n <= 135 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 135 ^ m := Nat.one_le_pow m 135 (by decide)
    rw [Nat.pow_succ]
    omega
