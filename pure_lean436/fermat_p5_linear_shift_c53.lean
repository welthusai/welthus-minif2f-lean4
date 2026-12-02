theorem fermat_p5_linear_shift_c53 (n : Nat) : ((n + 53) ^ 5) % 5 = (n + 53) % 5 := by
  have hpow : (n + 53) ^ 5 = (n + 53) * (n + 53) * (n + 53) * (n + 53) * (n + 53) := by grind
  rw [hpow]
  have hm : ((n + 53) * (n + 53) * (n + 53) * (n + 53) * (n + 53)) % 5 =
      (((n + 53) % 5) * ((n + 53) % 5) * ((n + 53) % 5) * ((n + 53) % 5) * ((n + 53) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 53) % 5 < 5 := Nat.mod_lt (n + 53) (by decide)
  match (n + 53) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
