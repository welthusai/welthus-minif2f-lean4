theorem fermat_p5_linear_shift_c20 (n : Nat) : ((n + 20) ^ 5) % 5 = (n + 20) % 5 := by
  have hpow : (n + 20) ^ 5 = (n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20) := by grind
  rw [hpow]
  have hm : ((n + 20) * (n + 20) * (n + 20) * (n + 20) * (n + 20)) % 5 =
      (((n + 20) % 5) * ((n + 20) % 5) * ((n + 20) % 5) * ((n + 20) % 5) * ((n + 20) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 20) % 5 < 5 := Nat.mod_lt (n + 20) (by decide)
  match (n + 20) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
