theorem bernoulli_exponential_k104 (n : Nat) : 1 + 104 * n <= 105 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 105 ^ m := Nat.one_le_pow m 105 (by decide)
    rw [Nat.pow_succ]
    omega
