theorem bernoulli_exponential_k118 (n : Nat) : 1 + 118 * n <= 119 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 119 ^ m := Nat.one_le_pow m 119 (by decide)
    rw [Nat.pow_succ]
    omega
