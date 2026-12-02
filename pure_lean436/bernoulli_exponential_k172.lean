theorem bernoulli_exponential_k172 (n : Nat) : 1 + 172 * n <= 173 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 173 ^ m := Nat.one_le_pow m 173 (by decide)
    rw [Nat.pow_succ]
    omega
