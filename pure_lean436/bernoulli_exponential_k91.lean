theorem bernoulli_exponential_k91 (n : Nat) : 1 + 91 * n <= 92 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 92 ^ m := Nat.one_le_pow m 92 (by decide)
    rw [Nat.pow_succ]
    omega
