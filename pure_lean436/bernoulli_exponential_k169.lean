theorem bernoulli_exponential_k169 (n : Nat) : 1 + 169 * n <= 170 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 170 ^ m := Nat.one_le_pow m 170 (by decide)
    rw [Nat.pow_succ]
    omega
