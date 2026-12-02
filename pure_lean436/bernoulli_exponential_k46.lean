theorem bernoulli_exponential_k46 (n : Nat) : 1 + 46 * n <= 47 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 47 ^ m := Nat.one_le_pow m 47 (by decide)
    rw [Nat.pow_succ]
    omega
