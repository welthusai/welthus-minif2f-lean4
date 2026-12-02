theorem fermat_p5_linear_shift_c43 (n : Nat) : ((n + 43) ^ 5) % 5 = (n + 43) % 5 := by
  have hpow : (n + 43) ^ 5 = (n + 43) * (n + 43) * (n + 43) * (n + 43) * (n + 43) := by grind
  rw [hpow]
  have hm : ((n + 43) * (n + 43) * (n + 43) * (n + 43) * (n + 43)) % 5 =
      (((n + 43) % 5) * ((n + 43) % 5) * ((n + 43) % 5) * ((n + 43) % 5) * ((n + 43) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 43) % 5 < 5 := Nat.mod_lt (n + 43) (by decide)
  match (n + 43) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
