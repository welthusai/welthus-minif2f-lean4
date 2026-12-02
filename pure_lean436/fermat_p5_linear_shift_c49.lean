theorem fermat_p5_linear_shift_c49 (n : Nat) : ((n + 49) ^ 5) % 5 = (n + 49) % 5 := by
  have hpow : (n + 49) ^ 5 = (n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49) := by grind
  rw [hpow]
  have hm : ((n + 49) * (n + 49) * (n + 49) * (n + 49) * (n + 49)) % 5 =
      (((n + 49) % 5) * ((n + 49) % 5) * ((n + 49) % 5) * ((n + 49) % 5) * ((n + 49) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 49) % 5 < 5 := Nat.mod_lt (n + 49) (by decide)
  match (n + 49) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
