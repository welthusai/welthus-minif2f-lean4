theorem bernoulli_exponential_k90 (n : Nat) : 1 + 90 * n <= 91 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 91 ^ m := Nat.one_le_pow m 91 (by decide)
    rw [Nat.pow_succ]
    omega
