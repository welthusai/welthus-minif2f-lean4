theorem bernoulli_exponential_k132 (n : Nat) : 1 + 132 * n <= 133 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 133 ^ m := Nat.one_le_pow m 133 (by decide)
    rw [Nat.pow_succ]
    omega
