theorem bernoulli_exponential_k87 (n : Nat) : 1 + 87 * n <= 88 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 88 ^ m := Nat.one_le_pow m 88 (by decide)
    rw [Nat.pow_succ]
    omega
