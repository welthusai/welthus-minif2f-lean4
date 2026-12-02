theorem fermat_p5_linear_shift_c50 (n : Nat) : ((n + 50) ^ 5) % 5 = (n + 50) % 5 := by
  have hpow : (n + 50) ^ 5 = (n + 50) * (n + 50) * (n + 50) * (n + 50) * (n + 50) := by grind
  rw [hpow]
  have hm : ((n + 50) * (n + 50) * (n + 50) * (n + 50) * (n + 50)) % 5 =
      (((n + 50) % 5) * ((n + 50) % 5) * ((n + 50) % 5) * ((n + 50) % 5) * ((n + 50) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 50) % 5 < 5 := Nat.mod_lt (n + 50) (by decide)
  match (n + 50) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
