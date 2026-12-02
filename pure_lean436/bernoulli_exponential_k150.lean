theorem bernoulli_exponential_k150 (n : Nat) : 1 + 150 * n <= 151 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 151 ^ m := Nat.one_le_pow m 151 (by decide)
    rw [Nat.pow_succ]
    omega
