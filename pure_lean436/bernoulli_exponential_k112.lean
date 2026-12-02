theorem bernoulli_exponential_k112 (n : Nat) : 1 + 112 * n <= 113 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 113 ^ m := Nat.one_le_pow m 113 (by decide)
    rw [Nat.pow_succ]
    omega
