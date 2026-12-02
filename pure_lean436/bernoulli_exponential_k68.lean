theorem bernoulli_exponential_k68 (n : Nat) : 1 + 68 * n <= 69 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 69 ^ m := Nat.one_le_pow m 69 (by decide)
    rw [Nat.pow_succ]
    omega
