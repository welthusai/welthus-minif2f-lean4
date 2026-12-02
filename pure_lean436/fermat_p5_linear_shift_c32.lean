theorem fermat_p5_linear_shift_c32 (n : Nat) : ((n + 32) ^ 5) % 5 = (n + 32) % 5 := by
  have hpow : (n + 32) ^ 5 = (n + 32) * (n + 32) * (n + 32) * (n + 32) * (n + 32) := by grind
  rw [hpow]
  have hm : ((n + 32) * (n + 32) * (n + 32) * (n + 32) * (n + 32)) % 5 =
      (((n + 32) % 5) * ((n + 32) % 5) * ((n + 32) % 5) * ((n + 32) % 5) * ((n + 32) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 32) % 5 < 5 := Nat.mod_lt (n + 32) (by decide)
  match (n + 32) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
