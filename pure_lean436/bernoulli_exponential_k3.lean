theorem bernoulli_exponential_k3 (n : Nat) : 1 + 3 * n <= 4 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 4 ^ m := Nat.one_le_pow m 4 (by decide)
    rw [Nat.pow_succ]
    omega
