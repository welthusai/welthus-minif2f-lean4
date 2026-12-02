theorem bernoulli_exponential_k40 (n : Nat) : 1 + 40 * n <= 41 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 41 ^ m := Nat.one_le_pow m 41 (by decide)
    rw [Nat.pow_succ]
    omega
