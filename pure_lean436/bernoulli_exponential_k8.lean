theorem bernoulli_exponential_k8 (n : Nat) : 1 + 8 * n <= 9 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 9 ^ m := Nat.one_le_pow m 9 (by decide)
    rw [Nat.pow_succ]
    omega
