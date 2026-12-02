theorem bernoulli_exponential_k178 (n : Nat) : 1 + 178 * n <= 179 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 179 ^ m := Nat.one_le_pow m 179 (by decide)
    rw [Nat.pow_succ]
    omega
