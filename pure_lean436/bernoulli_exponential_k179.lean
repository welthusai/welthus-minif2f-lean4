theorem bernoulli_exponential_k179 (n : Nat) : 1 + 179 * n <= 180 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 180 ^ m := Nat.one_le_pow m 180 (by decide)
    rw [Nat.pow_succ]
    omega
