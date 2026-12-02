theorem bernoulli_exponential_k151 (n : Nat) : 1 + 151 * n <= 152 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 152 ^ m := Nat.one_le_pow m 152 (by decide)
    rw [Nat.pow_succ]
    omega
