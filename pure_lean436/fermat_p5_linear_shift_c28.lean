theorem fermat_p5_linear_shift_c28 (n : Nat) : ((n + 28) ^ 5) % 5 = (n + 28) % 5 := by
  have hpow : (n + 28) ^ 5 = (n + 28) * (n + 28) * (n + 28) * (n + 28) * (n + 28) := by grind
  rw [hpow]
  have hm : ((n + 28) * (n + 28) * (n + 28) * (n + 28) * (n + 28)) % 5 =
      (((n + 28) % 5) * ((n + 28) % 5) * ((n + 28) % 5) * ((n + 28) % 5) * ((n + 28) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 28) % 5 < 5 := Nat.mod_lt (n + 28) (by decide)
  match (n + 28) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
