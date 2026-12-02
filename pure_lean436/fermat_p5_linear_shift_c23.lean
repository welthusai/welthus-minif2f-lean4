theorem fermat_p5_linear_shift_c23 (n : Nat) : ((n + 23) ^ 5) % 5 = (n + 23) % 5 := by
  have hpow : (n + 23) ^ 5 = (n + 23) * (n + 23) * (n + 23) * (n + 23) * (n + 23) := by grind
  rw [hpow]
  have hm : ((n + 23) * (n + 23) * (n + 23) * (n + 23) * (n + 23)) % 5 =
      (((n + 23) % 5) * ((n + 23) % 5) * ((n + 23) % 5) * ((n + 23) % 5) * ((n + 23) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 23) % 5 < 5 := Nat.mod_lt (n + 23) (by decide)
  match (n + 23) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
