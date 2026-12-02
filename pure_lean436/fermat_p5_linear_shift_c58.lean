theorem fermat_p5_linear_shift_c58 (n : Nat) : ((n + 58) ^ 5) % 5 = (n + 58) % 5 := by
  have hpow : (n + 58) ^ 5 = (n + 58) * (n + 58) * (n + 58) * (n + 58) * (n + 58) := by grind
  rw [hpow]
  have hm : ((n + 58) * (n + 58) * (n + 58) * (n + 58) * (n + 58)) % 5 =
      (((n + 58) % 5) * ((n + 58) % 5) * ((n + 58) % 5) * ((n + 58) % 5) * ((n + 58) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 58) % 5 < 5 := Nat.mod_lt (n + 58) (by decide)
  match (n + 58) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
