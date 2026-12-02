theorem bernoulli_exponential_k79 (n : Nat) : 1 + 79 * n <= 80 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 80 ^ m := Nat.one_le_pow m 80 (by decide)
    rw [Nat.pow_succ]
    omega
