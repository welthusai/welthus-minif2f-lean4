theorem bernoulli_exponential_k16 (n : Nat) : 1 + 16 * n <= 17 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 17 ^ m := Nat.one_le_pow m 17 (by decide)
    rw [Nat.pow_succ]
    omega
