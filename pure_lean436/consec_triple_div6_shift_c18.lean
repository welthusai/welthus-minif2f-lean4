theorem consec_triple_div6_shift_c18 (n : Nat) : (((n + 18) * (n + 19) * (n + 20)) % 6) = 0 := by
  have hm : ((n + 18) * (n + 19) * (n + 20)) % 6 =
      (((n + 18) % 6) * ((n + 19) % 6) * ((n + 20) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 18) % 6 < 6 := Nat.mod_lt (n + 18) (by decide)
  have h1 : (n + 19) % 6 = ((n + 18) % 6 + 1) % 6 := by omega
  have h2 : (n + 20) % 6 = ((n + 18) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 18) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
