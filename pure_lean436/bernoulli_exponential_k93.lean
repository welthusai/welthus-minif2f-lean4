theorem bernoulli_exponential_k93 (n : Nat) : 1 + 93 * n <= 94 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 94 ^ m := Nat.one_le_pow m 94 (by decide)
    rw [Nat.pow_succ]
    omega
