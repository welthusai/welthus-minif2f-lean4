theorem fermat_p5_linear_shift_c12 (n : Nat) : ((n + 12) ^ 5) % 5 = (n + 12) % 5 := by
  have hpow : (n + 12) ^ 5 = (n + 12) * (n + 12) * (n + 12) * (n + 12) * (n + 12) := by grind
  rw [hpow]
  have hm : ((n + 12) * (n + 12) * (n + 12) * (n + 12) * (n + 12)) % 5 =
      (((n + 12) % 5) * ((n + 12) % 5) * ((n + 12) % 5) * ((n + 12) % 5) * ((n + 12) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 12) % 5 < 5 := Nat.mod_lt (n + 12) (by decide)
  match (n + 12) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
