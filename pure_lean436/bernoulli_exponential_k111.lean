theorem bernoulli_exponential_k111 (n : Nat) : 1 + 111 * n <= 112 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 112 ^ m := Nat.one_le_pow m 112 (by decide)
    rw [Nat.pow_succ]
    omega
