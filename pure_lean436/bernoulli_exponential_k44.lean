theorem bernoulli_exponential_k44 (n : Nat) : 1 + 44 * n <= 45 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 45 ^ m := Nat.one_le_pow m 45 (by decide)
    rw [Nat.pow_succ]
    omega
