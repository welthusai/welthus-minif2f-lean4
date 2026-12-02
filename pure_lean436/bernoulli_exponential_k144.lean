theorem bernoulli_exponential_k144 (n : Nat) : 1 + 144 * n <= 145 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 145 ^ m := Nat.one_le_pow m 145 (by decide)
    rw [Nat.pow_succ]
    omega
