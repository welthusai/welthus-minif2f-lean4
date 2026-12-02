theorem consec_triple_div6_shift_c17 (n : Nat) : (((n + 17) * (n + 18) * (n + 19)) % 6) = 0 := by
  have hm : ((n + 17) * (n + 18) * (n + 19)) % 6 =
      (((n + 17) % 6) * ((n + 18) % 6) * ((n + 19) % 6)) % 6 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 17) % 6 < 6 := Nat.mod_lt (n + 17) (by decide)
  have h1 : (n + 18) % 6 = ((n + 17) % 6 + 1) % 6 := by omega
  have h2 : (n + 19) % 6 = ((n + 17) % 6 + 2) % 6 := by omega
  rw [h1, h2]
  match (n + 17) % 6, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide | 5, _ => decide
