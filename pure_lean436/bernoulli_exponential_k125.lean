theorem bernoulli_exponential_k125 (n : Nat) : 1 + 125 * n <= 126 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 126 ^ m := Nat.one_le_pow m 126 (by decide)
    rw [Nat.pow_succ]
    omega
