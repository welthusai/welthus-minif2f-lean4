theorem bernoulli_exponential_k120 (n : Nat) : 1 + 120 * n <= 121 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 121 ^ m := Nat.one_le_pow m 121 (by decide)
    rw [Nat.pow_succ]
    omega
