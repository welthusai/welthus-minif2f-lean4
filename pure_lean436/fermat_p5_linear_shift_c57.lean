theorem fermat_p5_linear_shift_c57 (n : Nat) : ((n + 57) ^ 5) % 5 = (n + 57) % 5 := by
  have hpow : (n + 57) ^ 5 = (n + 57) * (n + 57) * (n + 57) * (n + 57) * (n + 57) := by grind
  rw [hpow]
  have hm : ((n + 57) * (n + 57) * (n + 57) * (n + 57) * (n + 57)) % 5 =
      (((n + 57) % 5) * ((n + 57) % 5) * ((n + 57) % 5) * ((n + 57) % 5) * ((n + 57) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 57) % 5 < 5 := Nat.mod_lt (n + 57) (by decide)
  match (n + 57) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
