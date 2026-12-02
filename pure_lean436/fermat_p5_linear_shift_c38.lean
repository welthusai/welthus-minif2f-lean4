theorem fermat_p5_linear_shift_c38 (n : Nat) : ((n + 38) ^ 5) % 5 = (n + 38) % 5 := by
  have hpow : (n + 38) ^ 5 = (n + 38) * (n + 38) * (n + 38) * (n + 38) * (n + 38) := by grind
  rw [hpow]
  have hm : ((n + 38) * (n + 38) * (n + 38) * (n + 38) * (n + 38)) % 5 =
      (((n + 38) % 5) * ((n + 38) % 5) * ((n + 38) % 5) * ((n + 38) % 5) * ((n + 38) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 38) % 5 < 5 := Nat.mod_lt (n + 38) (by decide)
  match (n + 38) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
