theorem consec_triple_div6_shift_c13 (n : Nat) : (((n + 13) * (n + 14) * (n + 15)) % 6) = 0 := by
  have hm : ((n + 13) * (n + 14) * (n + 15)) % 6 =
      (((n + 13) % 6) * ((n + 14) % 6) * ((n + 15) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 13) % 6 < 6 := Nat.mod_lt (n + 13) (by decide)
  have h1 : (n + 14) % 6 = ((n + 13) % 6 + 1) % 6 := by omega
  have h2 : (n + 15) % 6 = ((n + 13) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 13) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
