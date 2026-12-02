theorem fermat_p5_linear_shift_c24 (n : Nat) : ((n + 24) ^ 5) % 5 = (n + 24) % 5 := by
  have hpow : (n + 24) ^ 5 = (n + 24) * (n + 24) * (n + 24) * (n + 24) * (n + 24) := by grind
  rw [hpow]
  have hm : ((n + 24) * (n + 24) * (n + 24) * (n + 24) * (n + 24)) % 5 =
      (((n + 24) % 5) * ((n + 24) % 5) * ((n + 24) % 5) * ((n + 24) % 5) * ((n + 24) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 24) % 5 < 5 := Nat.mod_lt (n + 24) (by decide)
  match (n + 24) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
