theorem bernoulli_exponential_k102 (n : Nat) : 1 + 102 * n <= 103 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 103 ^ m := Nat.one_le_pow m 103 (by decide)
    rw [Nat.pow_succ]
    omega
