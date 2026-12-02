theorem fermat_p5_linear_shift_c16 (n : Nat) : ((n + 16) ^ 5) % 5 = (n + 16) % 5 := by
  have hpow : (n + 16) ^ 5 = (n + 16) * (n + 16) * (n + 16) * (n + 16) * (n + 16) := by grind
  rw [hpow]
  have hm : ((n + 16) * (n + 16) * (n + 16) * (n + 16) * (n + 16)) % 5 =
      (((n + 16) % 5) * ((n + 16) % 5) * ((n + 16) % 5) * ((n + 16) % 5) * ((n + 16) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 16) % 5 < 5 := Nat.mod_lt (n + 16) (by decide)
  match (n + 16) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
