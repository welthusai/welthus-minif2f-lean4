theorem bernoulli_exponential_k80 (n : Nat) : 1 + 80 * n <= 81 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 81 ^ m := Nat.one_le_pow m 81 (by decide)
    rw [Nat.pow_succ]
    omega
