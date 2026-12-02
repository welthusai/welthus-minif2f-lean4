theorem bernoulli_exponential_k83 (n : Nat) : 1 + 83 * n <= 84 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 84 ^ m := Nat.one_le_pow m 84 (by decide)
    rw [Nat.pow_succ]
    omega
