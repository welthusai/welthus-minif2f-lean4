theorem bernoulli_exponential_k180 (n : Nat) : 1 + 180 * n <= 181 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 181 ^ m := Nat.one_le_pow m 181 (by decide)
    rw [Nat.pow_succ]
    omega
