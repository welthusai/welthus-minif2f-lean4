theorem fermat_p5_linear_shift_c27 (n : Nat) : ((n + 27) ^ 5) % 5 = (n + 27) % 5 := by
  have hpow : (n + 27) ^ 5 = (n + 27) * (n + 27) * (n + 27) * (n + 27) * (n + 27) := by grind
  rw [hpow]
  have hm : ((n + 27) * (n + 27) * (n + 27) * (n + 27) * (n + 27)) % 5 =
      (((n + 27) % 5) * ((n + 27) % 5) * ((n + 27) % 5) * ((n + 27) % 5) * ((n + 27) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 27) % 5 < 5 := Nat.mod_lt (n + 27) (by decide)
  match (n + 27) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
