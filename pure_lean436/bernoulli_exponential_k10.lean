theorem bernoulli_exponential_k10 (n : Nat) : 1 + 10 * n <= 11 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 11 ^ m := Nat.one_le_pow m 11 (by decide)
    rw [Nat.pow_succ]
    omega
