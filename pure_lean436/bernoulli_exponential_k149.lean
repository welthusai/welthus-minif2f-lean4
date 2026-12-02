theorem bernoulli_exponential_k149 (n : Nat) : 1 + 149 * n <= 150 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 150 ^ m := Nat.one_le_pow m 150 (by decide)
    rw [Nat.pow_succ]
    omega
