theorem fermat_p7_linear_shift_c20 (n : Nat) : ((n + 20) ^ 7) % 7 = (n + 20) % 7 := by
  have hpow : (n + 20) ^ 7 = (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) := by grind
  rw [hpow]
  have hm : ((n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20)) % 7 =
      (((n + 20) % 7) * ((n + 20) % 7) * ((n + 20) % 7) * ((n + 20) % 7) * ((n + 20) % 7) * ((n + 20) % 7) * ((n + 20) % 7)) % 7 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 20) % 7 < 7 := Nat.mod_lt (n + 20) (by decide)
  match (n + 20) % 7, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide | 6, _ => decide
