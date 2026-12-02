theorem fermat_p5_linear_shift_c8 (n : Nat) : ((n + 8) ^ 5) % 5 = (n + 8) % 5 := by
  have hpow : (n + 8) ^ 5 = (n + 8) * (n + 8) * (n + 8) * (n + 8) * (n + 8) := by grind
  rw [hpow]
  have hm : ((n + 8) * (n + 8) * (n + 8) * (n + 8) * (n + 8)) % 5 =
      (((n + 8) % 5) * ((n + 8) % 5) * ((n + 8) % 5) * ((n + 8) % 5) * ((n + 8) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 8) % 5 < 5 := Nat.mod_lt (n + 8) (by decide)
  match (n + 8) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
