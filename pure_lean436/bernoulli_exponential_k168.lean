theorem bernoulli_exponential_k168 (n : Nat) : 1 + 168 * n <= 169 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 169 ^ m := Nat.one_le_pow m 169 (by decide)
    rw [Nat.pow_succ]
    omega
