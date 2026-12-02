theorem fermat_p5_linear_shift_c41 (n : Nat) : ((n + 41) ^ 5) % 5 = (n + 41) % 5 := by
  have hpow : (n + 41) ^ 5 = (n + 41) * (n + 41) * (n + 41) * (n + 41) * (n + 41) := by grind
  rw [hpow]
  have hm : ((n + 41) * (n + 41) * (n + 41) * (n + 41) * (n + 41)) % 5 =
      (((n + 41) % 5) * ((n + 41) % 5) * ((n + 41) % 5) * ((n + 41) % 5) * ((n + 41) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 41) % 5 < 5 := Nat.mod_lt (n + 41) (by decide)
  match (n + 41) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
