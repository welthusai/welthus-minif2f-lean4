theorem bernoulli_exponential_k163 (n : Nat) : 1 + 163 * n <= 164 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 164 ^ m := Nat.one_le_pow m 164 (by decide)
    rw [Nat.pow_succ]
    omega
