theorem fermat_p7_linear_shift_c49 (n : Nat) : ((n + 49) ^ 7) % 7 = (n + 49) % 7 := by
  have hpow : (n + 49) ^ 7 = (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) := by grind
  rw [hpow]
  have hm : ((n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49)) % 7 =
      (((n + 49) % 7) * ((n + 49) % 7) * ((n + 49) % 7) * ((n + 49) % 7) * ((n + 49) % 7) * ((n + 49) % 7) * ((n + 49) % 7)) % 7 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 49) % 7 < 7 := Nat.mod_lt (n + 49) (by decide)
  match (n + 49) % 7, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide | 6, _ => decide
