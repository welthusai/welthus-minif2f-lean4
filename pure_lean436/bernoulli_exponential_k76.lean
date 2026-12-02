theorem bernoulli_exponential_k76 (n : Nat) : 1 + 76 * n <= 77 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 77 ^ m := Nat.one_le_pow m 77 (by decide)
    rw [Nat.pow_succ]
    omega
