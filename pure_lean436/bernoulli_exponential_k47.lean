theorem bernoulli_exponential_k47 (n : Nat) : 1 + 47 * n <= 48 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 48 ^ m := Nat.one_le_pow m 48 (by decide)
    rw [Nat.pow_succ]
    omega
