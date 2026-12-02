theorem bernoulli_exponential_k86 (n : Nat) : 1 + 86 * n <= 87 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 87 ^ m := Nat.one_le_pow m 87 (by decide)
    rw [Nat.pow_succ]
    omega
