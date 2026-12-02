theorem bernoulli_exponential_k21 (n : Nat) : 1 + 21 * n <= 22 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 22 ^ m := Nat.one_le_pow m 22 (by decide)
    rw [Nat.pow_succ]
    omega
