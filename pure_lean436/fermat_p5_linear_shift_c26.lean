theorem fermat_p5_linear_shift_c26 (n : Nat) : ((n + 26) ^ 5) % 5 = (n + 26) % 5 := by
  have hpow : (n + 26) ^ 5 = (n + 26) * (n + 26) * (n + 26) * (n + 26) * (n + 26) := by grind
  rw [hpow]
  have hm : ((n + 26) * (n + 26) * (n + 26) * (n + 26) * (n + 26)) % 5 =
      (((n + 26) % 5) * ((n + 26) % 5) * ((n + 26) % 5) * ((n + 26) % 5) * ((n + 26) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 26) % 5 < 5 := Nat.mod_lt (n + 26) (by decide)
  match (n + 26) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
