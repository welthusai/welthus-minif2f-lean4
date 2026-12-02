theorem fermat_p5_linear_shift_c44 (n : Nat) : ((n + 44) ^ 5) % 5 = (n + 44) % 5 := by
  have hpow : (n + 44) ^ 5 = (n + 44) * (n + 44) * (n + 44) * (n + 44) * (n + 44) := by grind
  rw [hpow]
  have hm : ((n + 44) * (n + 44) * (n + 44) * (n + 44) * (n + 44)) % 5 =
      (((n + 44) % 5) * ((n + 44) % 5) * ((n + 44) % 5) * ((n + 44) % 5) * ((n + 44) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 44) % 5 < 5 := Nat.mod_lt (n + 44) (by decide)
  match (n + 44) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
