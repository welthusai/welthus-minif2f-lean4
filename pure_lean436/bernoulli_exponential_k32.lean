theorem bernoulli_exponential_k32 (n : Nat) : 1 + 32 * n <= 33 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 33 ^ m := Nat.one_le_pow m 33 (by decide)
    rw [Nat.pow_succ]
    omega
