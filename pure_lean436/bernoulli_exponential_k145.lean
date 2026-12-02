theorem bernoulli_exponential_k145 (n : Nat) : 1 + 145 * n <= 146 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 146 ^ m := Nat.one_le_pow m 146 (by decide)
    rw [Nat.pow_succ]
    omega
