theorem fermat_p5_linear_shift_c17 (n : Nat) : ((n + 17) ^ 5) % 5 = (n + 17) % 5 := by
  have hpow : (n + 17) ^ 5 = (n + 17) * (n + 17) * (n + 17) * (n + 17) * (n + 17) := by grind
  rw [hpow]
  have hm : ((n + 17) * (n + 17) * (n + 17) * (n + 17) * (n + 17)) % 5 =
      (((n + 17) % 5) * ((n + 17) % 5) * ((n + 17) % 5) * ((n + 17) % 5) * ((n + 17) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 17) % 5 < 5 := Nat.mod_lt (n + 17) (by decide)
  match (n + 17) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
