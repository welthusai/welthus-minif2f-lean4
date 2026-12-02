theorem bernoulli_exponential_k124 (n : Nat) : 1 + 124 * n <= 125 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 125 ^ m := Nat.one_le_pow m 125 (by decide)
    rw [Nat.pow_succ]
    omega
