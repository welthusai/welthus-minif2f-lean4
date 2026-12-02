theorem bernoulli_exponential_k39 (n : Nat) : 1 + 39 * n <= 40 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 40 ^ m := Nat.one_le_pow m 40 (by decide)
    rw [Nat.pow_succ]
    omega
