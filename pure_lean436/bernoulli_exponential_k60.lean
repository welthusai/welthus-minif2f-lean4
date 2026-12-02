theorem bernoulli_exponential_k60 (n : Nat) : 1 + 60 * n <= 61 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 61 ^ m := Nat.one_le_pow m 61 (by decide)
    rw [Nat.pow_succ]
    omega
