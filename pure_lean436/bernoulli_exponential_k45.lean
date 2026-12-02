theorem bernoulli_exponential_k45 (n : Nat) : 1 + 45 * n <= 46 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 46 ^ m := Nat.one_le_pow m 46 (by decide)
    rw [Nat.pow_succ]
    omega
