theorem fermat_p5_linear_shift_c19 (n : Nat) : ((n + 19) ^ 5) % 5 = (n + 19) % 5 := by
  have hpow : (n + 19) ^ 5 = (n + 19) * (n + 19) * (n + 19) * (n + 19) * (n + 19) := by grind
  rw [hpow]
  have hm : ((n + 19) * (n + 19) * (n + 19) * (n + 19) * (n + 19)) % 5 =
      (((n + 19) % 5) * ((n + 19) % 5) * ((n + 19) % 5) * ((n + 19) % 5) * ((n + 19) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 19) % 5 < 5 := Nat.mod_lt (n + 19) (by decide)
  match (n + 19) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
