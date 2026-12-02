theorem consec_triple_div6_shift_c32 (n : Nat) : (((n + 32) * (n + 33) * (n + 34)) % 6) = 0 := by
  have hm : ((n + 32) * (n + 33) * (n + 34)) % 6 =
      (((n + 32) % 6) * ((n + 33) % 6) * ((n + 34) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 32) % 6 < 6 := Nat.mod_lt (n + 32) (by decide)
  have h1 : (n + 33) % 6 = ((n + 32) % 6 + 1) % 6 := by omega
  have h2 : (n + 34) % 6 = ((n + 32) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 32) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
