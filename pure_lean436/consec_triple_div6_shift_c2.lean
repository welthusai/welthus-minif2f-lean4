theorem consec_triple_div6_shift_c2 (n : Nat) : (((n + 2) * (n + 3) * (n + 4)) % 6) = 0 := by
  have hm : ((n + 2) * (n + 3) * (n + 4)) % 6 =
      (((n + 2) % 6) * ((n + 3) % 6) * ((n + 4) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 2) % 6 < 6 := Nat.mod_lt (n + 2) (by decide)
  have h1 : (n + 3) % 6 = ((n + 2) % 6 + 1) % 6 := by omega
  have h2 : (n + 4) % 6 = ((n + 2) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 2) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
