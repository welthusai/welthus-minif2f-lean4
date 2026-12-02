theorem bernoulli_exponential_k143 (n : Nat) : 1 + 143 * n <= 144 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 <= 144 ^ m := Nat.one_le_pow m 144 (by decide)
    rw [Nat.pow_succ]
    omega
