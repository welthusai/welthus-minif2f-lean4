theorem fermat_p5_linear_shift_c9 (n : Nat) : ((n + 9) ^ 5) % 5 = (n + 9) % 5 := by
  have hpow : (n + 9) ^ 5 = (n + 9) * (n + 9) * (n + 9) * (n + 9) * (n + 9) := by grind
  rw [hpow]
  have hm : ((n + 9) * (n + 9) * (n + 9) * (n + 9) * (n + 9)) % 5 =
      (((n + 9) % 5) * ((n + 9) % 5) * ((n + 9) % 5) * ((n + 9) % 5) * ((n + 9) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 9) % 5 < 5 := Nat.mod_lt (n + 9) (by decide)
  match (n + 9) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
