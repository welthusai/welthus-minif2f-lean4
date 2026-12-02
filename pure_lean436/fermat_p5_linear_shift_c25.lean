theorem fermat_p5_linear_shift_c25 (n : Nat) : ((n + 25) ^ 5) % 5 = (n + 25) % 5 := by
  have hpow : (n + 25) ^ 5 = (n + 25) * (n + 25) * (n + 25) * (n + 25) * (n + 25) := by grind
  rw [hpow]
  have hm : ((n + 25) * (n + 25) * (n + 25) * (n + 25) * (n + 25)) % 5 =
      (((n + 25) % 5) * ((n + 25) % 5) * ((n + 25) % 5) * ((n + 25) % 5) * ((n + 25) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 25) % 5 < 5 := Nat.mod_lt (n + 25) (by decide)
  match (n + 25) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
