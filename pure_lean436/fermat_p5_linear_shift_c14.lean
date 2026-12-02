theorem fermat_p5_linear_shift_c14 (n : Nat) : ((n + 14) ^ 5) % 5 = (n + 14) % 5 := by
  have hpow : (n + 14) ^ 5 = (n + 14) * (n + 14) * (n + 14) * (n + 14) * (n + 14) := by grind
  rw [hpow]
  have hm : ((n + 14) * (n + 14) * (n + 14) * (n + 14) * (n + 14)) % 5 =
      (((n + 14) % 5) * ((n + 14) % 5) * ((n + 14) % 5) * ((n + 14) % 5) * ((n + 14) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 14) % 5 < 5 := Nat.mod_lt (n + 14) (by decide)
  match (n + 14) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
