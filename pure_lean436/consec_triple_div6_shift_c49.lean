theorem consec_triple_div6_shift_c49 (n : Nat) : (((n + 49) * (n + 50) * (n + 51)) % 6) = 0 := by
  have hm : ((n + 49) * (n + 50) * (n + 51)) % 6 =
      (((n + 49) % 6) * ((n + 50) % 6) * ((n + 51) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 49) % 6 < 6 := Nat.mod_lt (n + 49) (by decide)
  have h1 : (n + 50) % 6 = ((n + 49) % 6 + 1) % 6 := by omega
  have h2 : (n + 51) % 6 = ((n + 49) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 49) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
