theorem bernoulli_exponential_k52 (n : Nat) : 1 + 52 * n <= 53 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 53 ^ m := Nat.one_le_pow m 53 (by decide)
    rw [Nat.pow_succ]
    omega
