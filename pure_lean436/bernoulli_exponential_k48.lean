theorem bernoulli_exponential_k48 (n : Nat) : 1 + 48 * n <= 49 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 49 ^ m := Nat.one_le_pow m 49 (by decide)
    rw [Nat.pow_succ]
    omega
