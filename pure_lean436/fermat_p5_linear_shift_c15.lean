theorem fermat_p5_linear_shift_c15 (n : Nat) : ((n + 15) ^ 5) % 5 = (n + 15) % 5 := by
  have hpow : (n + 15) ^ 5 = (n + 15) * (n + 15) * (n + 15) * (n + 15) * (n + 15) := by grind
  rw [hpow]
  have hm : ((n + 15) * (n + 15) * (n + 15) * (n + 15) * (n + 15)) % 5 =
      (((n + 15) % 5) * ((n + 15) % 5) * ((n + 15) % 5) * ((n + 15) % 5) * ((n + 15) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 15) % 5 < 5 := Nat.mod_lt (n + 15) (by decide)
  match (n + 15) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
