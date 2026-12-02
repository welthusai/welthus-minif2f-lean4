theorem fermat_p5_linear_shift_c1 (n : Nat) : ((n + 1) ^ 5) % 5 = (n + 1) % 5 := by
  have hpow : (n + 1) ^ 5 = (n + 1) * (n + 1) * (n + 1) * (n + 1) * (n + 1) := by grind
  rw [hpow]
  have hm : ((n + 1) * (n + 1) * (n + 1) * (n + 1) * (n + 1)) % 5 =
      (((n + 1) % 5) * ((n + 1) % 5) * ((n + 1) % 5) * ((n + 1) % 5) * ((n + 1) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 1) % 5 < 5 := Nat.mod_lt (n + 1) (by decide)
  match (n + 1) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
