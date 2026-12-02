theorem fermat_p5_linear_shift_c13 (n : Nat) : ((n + 13) ^ 5) % 5 = (n + 13) % 5 := by
  have hpow : (n + 13) ^ 5 = (n + 13) * (n + 13) * (n + 13) * (n + 13) * (n + 13) := by grind
  rw [hpow]
  have hm : ((n + 13) * (n + 13) * (n + 13) * (n + 13) * (n + 13)) % 5 =
      (((n + 13) % 5) * ((n + 13) % 5) * ((n + 13) % 5) * ((n + 13) % 5) * ((n + 13) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 13) % 5 < 5 := Nat.mod_lt (n + 13) (by decide)
  match (n + 13) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
