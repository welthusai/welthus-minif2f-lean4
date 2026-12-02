theorem bernoulli_exponential_k61 (n : Nat) : 1 + 61 * n <= 62 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 62 ^ m := Nat.one_le_pow m 62 (by decide)
    rw [Nat.pow_succ]
    omega
