theorem bernoulli_exponential_k101 (n : Nat) : 1 + 101 * n <= 102 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 102 ^ m := Nat.one_le_pow m 102 (by decide)
    rw [Nat.pow_succ]
    omega
