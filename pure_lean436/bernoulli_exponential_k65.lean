theorem bernoulli_exponential_k65 (n : Nat) : 1 + 65 * n <= 66 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 66 ^ m := Nat.one_le_pow m 66 (by decide)
    rw [Nat.pow_succ]
    omega
