theorem fermat_p5_linear_shift_c40 (n : Nat) : ((n + 40) ^ 5) % 5 = (n + 40) % 5 := by
  have hpow : (n + 40) ^ 5 = (n + 40) * (n + 40) * (n + 40) * (n + 40) * (n + 40) := by grind
  rw [hpow]
  have hm : ((n + 40) * (n + 40) * (n + 40) * (n + 40) * (n + 40)) % 5 =
      (((n + 40) % 5) * ((n + 40) % 5) * ((n + 40) % 5) * ((n + 40) % 5) * ((n + 40) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 40) % 5 < 5 := Nat.mod_lt (n + 40) (by decide)
  match (n + 40) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
