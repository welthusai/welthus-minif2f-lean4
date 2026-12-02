theorem fermat_p7_linear_shift_c10 (n : Nat) : ((n + 10) ^ 7) % 7 = (n + 10) % 7 := by
  have hpow : (n + 10) ^ 7 = (n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10) := by grind
  rw [hpow]
  have hm : ((n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10) * (n + 10)) % 7 =
      (((n + 10) % 7) * ((n + 10) % 7) * ((n + 10) % 7) * ((n + 10) % 7) * ((n + 10) % 7) * ((n + 10) % 7) * ((n + 10) % 7)) % 7 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 10) % 7 < 7 := Nat.mod_lt (n + 10) (by decide)
  match (n + 10) % 7, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide | 6, _ => decide
