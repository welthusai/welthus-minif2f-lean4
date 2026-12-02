theorem bernoulli_exponential_k128 (n : Nat) : 1 + 128 * n <= 129 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 129 ^ m := Nat.one_le_pow m 129 (by decide)
    rw [Nat.pow_succ]
    omega
