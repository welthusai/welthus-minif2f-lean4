theorem bernoulli_exponential_k171 (n : Nat) : 1 + 171 * n <= 172 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 172 ^ m := Nat.one_le_pow m 172 (by decide)
    rw [Nat.pow_succ]
    omega
