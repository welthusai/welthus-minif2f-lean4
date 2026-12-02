theorem bernoulli_exponential_k37 (n : Nat) : 1 + 37 * n <= 38 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 38 ^ m := Nat.one_le_pow m 38 (by decide)
    rw [Nat.pow_succ]
    omega
