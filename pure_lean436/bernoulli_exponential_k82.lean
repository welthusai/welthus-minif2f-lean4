theorem bernoulli_exponential_k82 (n : Nat) : 1 + 82 * n <= 83 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 83 ^ m := Nat.one_le_pow m 83 (by decide)
    rw [Nat.pow_succ]
    omega
