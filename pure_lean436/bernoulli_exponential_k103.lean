theorem bernoulli_exponential_k103 (n : Nat) : 1 + 103 * n <= 104 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 104 ^ m := Nat.one_le_pow m 104 (by decide)
    rw [Nat.pow_succ]
    omega
