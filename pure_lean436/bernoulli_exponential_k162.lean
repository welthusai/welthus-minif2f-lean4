theorem bernoulli_exponential_k162 (n : Nat) : 1 + 162 * n <= 163 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 163 ^ m := Nat.one_le_pow m 163 (by decide)
    rw [Nat.pow_succ]
    omega
