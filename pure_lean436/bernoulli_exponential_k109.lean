theorem bernoulli_exponential_k109 (n : Nat) : 1 + 109 * n <= 110 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 110 ^ m := Nat.one_le_pow m 110 (by decide)
    rw [Nat.pow_succ]
    omega
