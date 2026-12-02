theorem bernoulli_exponential_k97 (n : Nat) : 1 + 97 * n <= 98 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 98 ^ m := Nat.one_le_pow m 98 (by decide)
    rw [Nat.pow_succ]
    omega
