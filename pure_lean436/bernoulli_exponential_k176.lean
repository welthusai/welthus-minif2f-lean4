theorem bernoulli_exponential_k176 (n : Nat) : 1 + 176 * n <= 177 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 177 ^ m := Nat.one_le_pow m 177 (by decide)
    rw [Nat.pow_succ]
    omega
