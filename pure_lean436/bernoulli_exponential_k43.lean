theorem bernoulli_exponential_k43 (n : Nat) : 1 + 43 * n <= 44 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 44 ^ m := Nat.one_le_pow m 44 (by decide)
    rw [Nat.pow_succ]
    omega
