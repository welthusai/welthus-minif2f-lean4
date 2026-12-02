theorem bernoulli_exponential_k157 (n : Nat) : 1 + 157 * n <= 158 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 158 ^ m := Nat.one_le_pow m 158 (by decide)
    rw [Nat.pow_succ]
    omega
