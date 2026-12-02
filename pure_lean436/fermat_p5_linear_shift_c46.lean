theorem fermat_p5_linear_shift_c46 (n : Nat) : ((n + 46) ^ 5) % 5 = (n + 46) % 5 := by
  have hpow : (n + 46) ^ 5 = (n + 46) * (n + 46) * (n + 46) * (n + 46) * (n + 46) := by grind
  rw [hpow]
  have hm : ((n + 46) * (n + 46) * (n + 46) * (n + 46) * (n + 46)) % 5 =
      (((n + 46) % 5) * ((n + 46) % 5) * ((n + 46) % 5) * ((n + 46) % 5) * ((n + 46) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 46) % 5 < 5 := Nat.mod_lt (n + 46) (by decide)
  match (n + 46) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
