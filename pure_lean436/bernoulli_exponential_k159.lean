theorem bernoulli_exponential_k159 (n : Nat) : 1 + 159 * n <= 160 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 160 ^ m := Nat.one_le_pow m 160 (by decide)
    rw [Nat.pow_succ]
    omega
