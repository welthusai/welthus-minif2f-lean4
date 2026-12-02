theorem bernoulli_exponential_k34 (n : Nat) : 1 + 34 * n <= 35 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 35 ^ m := Nat.one_le_pow m 35 (by decide)
    rw [Nat.pow_succ]
    omega
