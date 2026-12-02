theorem bernoulli_exponential_k63 (n : Nat) : 1 + 63 * n <= 64 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 64 ^ m := Nat.one_le_pow m 64 (by decide)
    rw [Nat.pow_succ]
    omega
