theorem bernoulli_exponential_k41 (n : Nat) : 1 + 41 * n <= 42 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 42 ^ m := Nat.one_le_pow m 42 (by decide)
    rw [Nat.pow_succ]
    omega
