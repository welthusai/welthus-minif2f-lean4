theorem bernoulli_exponential_k51 (n : Nat) : 1 + 51 * n <= 52 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 52 ^ m := Nat.one_le_pow m 52 (by decide)
    rw [Nat.pow_succ]
    omega
