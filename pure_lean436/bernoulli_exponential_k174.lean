theorem bernoulli_exponential_k174 (n : Nat) : 1 + 174 * n <= 175 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 175 ^ m := Nat.one_le_pow m 175 (by decide)
    rw [Nat.pow_succ]
    omega
