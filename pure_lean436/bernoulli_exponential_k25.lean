theorem bernoulli_exponential_k25 (n : Nat) : 1 + 25 * n <= 26 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 26 ^ m := Nat.one_le_pow m 26 (by decide)
    rw [Nat.pow_succ]
    omega
