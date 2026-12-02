theorem bernoulli_exponential_k173 (n : Nat) : 1 + 173 * n <= 174 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 174 ^ m := Nat.one_le_pow m 174 (by decide)
    rw [Nat.pow_succ]
    omega
