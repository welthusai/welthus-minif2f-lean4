theorem fermat_p5_linear_shift_c37 (n : Nat) : ((n + 37) ^ 5) % 5 = (n + 37) % 5 := by
  have hpow : (n + 37) ^ 5 = (n + 37) * (n + 37) * (n + 37) * (n + 37) * (n + 37) := by grind
  rw [hpow]
  have hm : ((n + 37) * (n + 37) * (n + 37) * (n + 37) * (n + 37)) % 5 =
      (((n + 37) % 5) * ((n + 37) % 5) * ((n + 37) % 5) * ((n + 37) % 5) * ((n + 37) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 37) % 5 < 5 := Nat.mod_lt (n + 37) (by decide)
  match (n + 37) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
