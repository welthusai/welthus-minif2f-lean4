theorem bernoulli_exponential_k24 (n : Nat) : 1 + 24 * n <= 25 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 25 ^ m := Nat.one_le_pow m 25 (by decide)
    rw [Nat.pow_succ]
    omega
