theorem bernoulli_exponential_k121 (n : Nat) : 1 + 121 * n <= 122 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 122 ^ m := Nat.one_le_pow m 122 (by decide)
    rw [Nat.pow_succ]
    omega
