theorem bernoulli_exponential_k64 (n : Nat) : 1 + 64 * n <= 65 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 65 ^ m := Nat.one_le_pow m 65 (by decide)
    rw [Nat.pow_succ]
    omega
