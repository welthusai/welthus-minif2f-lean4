theorem bernoulli_exponential_k177 (n : Nat) : 1 + 177 * n <= 178 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 178 ^ m := Nat.one_le_pow m 178 (by decide)
    rw [Nat.pow_succ]
    omega
