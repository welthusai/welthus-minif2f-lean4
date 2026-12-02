theorem bernoulli_exponential_k18 (n : Nat) : 1 + 18 * n <= 19 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 19 ^ m := Nat.one_le_pow m 19 (by decide)
    rw [Nat.pow_succ]
    omega
