theorem bernoulli_exponential_k146 (n : Nat) : 1 + 146 * n <= 147 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 147 ^ m := Nat.one_le_pow m 147 (by decide)
    rw [Nat.pow_succ]
    omega
