theorem fermat_p5_linear_shift_c51 (n : Nat) : ((n + 51) ^ 5) % 5 = (n + 51) % 5 := by
  have hpow : (n + 51) ^ 5 = (n + 51) * (n + 51) * (n + 51) * (n + 51) * (n + 51) := by grind
  rw [hpow]
  have hm : ((n + 51) * (n + 51) * (n + 51) * (n + 51) * (n + 51)) % 5 =
      (((n + 51) % 5) * ((n + 51) % 5) * ((n + 51) % 5) * ((n + 51) % 5) * ((n + 51) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 51) % 5 < 5 := Nat.mod_lt (n + 51) (by decide)
  match (n + 51) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
