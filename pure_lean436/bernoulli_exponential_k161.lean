theorem bernoulli_exponential_k161 (n : Nat) : 1 + 161 * n <= 162 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 162 ^ m := Nat.one_le_pow m 162 (by decide)
    rw [Nat.pow_succ]
    omega
