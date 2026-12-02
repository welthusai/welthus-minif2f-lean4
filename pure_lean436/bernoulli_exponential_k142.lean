theorem bernoulli_exponential_k142 (n : Nat) : 1 + 142 * n <= 143 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 143 ^ m := Nat.one_le_pow m 143 (by decide)
    rw [Nat.pow_succ]
    omega
