theorem bernoulli_exponential_k77 (n : Nat) : 1 + 77 * n <= 78 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 78 ^ m := Nat.one_le_pow m 78 (by decide)
    rw [Nat.pow_succ]
    omega
