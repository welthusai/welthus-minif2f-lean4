theorem bernoulli_exponential_k152 (n : Nat) : 1 + 152 * n <= 153 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 153 ^ m := Nat.one_le_pow m 153 (by decide)
    rw [Nat.pow_succ]
    omega
