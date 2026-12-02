theorem bernoulli_exponential_k153 (n : Nat) : 1 + 153 * n <= 154 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 154 ^ m := Nat.one_le_pow m 154 (by decide)
    rw [Nat.pow_succ]
    omega
