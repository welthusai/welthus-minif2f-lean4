theorem fermat_p5_linear_shift_c7 (n : Nat) : ((n + 7) ^ 5) % 5 = (n + 7) % 5 := by
  have hpow : (n + 7) ^ 5 = (n + 7) * (n + 7) * (n + 7) * (n + 7) * (n + 7) := by grind
  rw [hpow]
  have hm : ((n + 7) * (n + 7) * (n + 7) * (n + 7) * (n + 7)) % 5 =
      (((n + 7) % 5) * ((n + 7) % 5) * ((n + 7) % 5) * ((n + 7) % 5) * ((n + 7) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 7) % 5 < 5 := Nat.mod_lt (n + 7) (by decide)
  match (n + 7) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
