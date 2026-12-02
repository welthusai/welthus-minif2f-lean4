theorem bernoulli_exponential_k59 (n : Nat) : 1 + 59 * n <= 60 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 60 ^ m := Nat.one_le_pow m 60 (by decide)
    rw [Nat.pow_succ]
    omega
