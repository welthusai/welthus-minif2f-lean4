theorem fermat_p5_linear_shift_c18 (n : Nat) : ((n + 18) ^ 5) % 5 = (n + 18) % 5 := by
  have hpow : (n + 18) ^ 5 = (n + 18) * (n + 18) * (n + 18) * (n + 18) * (n + 18) := by grind
  rw [hpow]
  have hm : ((n + 18) * (n + 18) * (n + 18) * (n + 18) * (n + 18)) % 5 =
      (((n + 18) % 5) * ((n + 18) % 5) * ((n + 18) % 5) * ((n + 18) % 5) * ((n + 18) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 18) % 5 < 5 := Nat.mod_lt (n + 18) (by decide)
  match (n + 18) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
