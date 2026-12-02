theorem bernoulli_exponential_k20 (n : Nat) : 1 + 20 * n <= 21 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 21 ^ m := Nat.one_le_pow m 21 (by decide)
    rw [Nat.pow_succ]
    omega
