theorem fermat_p5_linear_shift_c3 (n : Nat) : ((n + 3) ^ 5) % 5 = (n + 3) % 5 := by
  have hpow : (n + 3) ^ 5 = (n + 3) * (n + 3) * (n + 3) * (n + 3) * (n + 3) := by grind
  rw [hpow]
  have hm : ((n + 3) * (n + 3) * (n + 3) * (n + 3) * (n + 3)) % 5 =
      (((n + 3) % 5) * ((n + 3) % 5) * ((n + 3) % 5) * ((n + 3) % 5) * ((n + 3) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 3) % 5 < 5 := Nat.mod_lt (n + 3) (by decide)
  match (n + 3) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
