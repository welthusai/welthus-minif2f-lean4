theorem bernoulli_exponential_k156 (n : Nat) : 1 + 156 * n <= 157 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 157 ^ m := Nat.one_le_pow m 157 (by decide)
    rw [Nat.pow_succ]
    omega
