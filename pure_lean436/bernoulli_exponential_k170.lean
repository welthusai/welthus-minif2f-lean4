theorem bernoulli_exponential_k170 (n : Nat) : 1 + 170 * n <= 171 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 171 ^ m := Nat.one_le_pow m 171 (by decide)
    rw [Nat.pow_succ]
    omega
