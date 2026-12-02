theorem fermat_p5_linear_shift_c39 (n : Nat) : ((n + 39) ^ 5) % 5 = (n + 39) % 5 := by
  have hpow : (n + 39) ^ 5 = (n + 39) * (n + 39) * (n + 39) * (n + 39) * (n + 39) := by grind
  rw [hpow]
  have hm : ((n + 39) * (n + 39) * (n + 39) * (n + 39) * (n + 39)) % 5 =
      (((n + 39) % 5) * ((n + 39) % 5) * ((n + 39) % 5) * ((n + 39) % 5) * ((n + 39) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 39) % 5 < 5 := Nat.mod_lt (n + 39) (by decide)
  match (n + 39) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
