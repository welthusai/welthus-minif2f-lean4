theorem fermat_p5_linear_shift_c48 (n : Nat) : ((n + 48) ^ 5) % 5 = (n + 48) % 5 := by
  have hpow : (n + 48) ^ 5 = (n + 48) * (n + 48) * (n + 48) * (n + 48) * (n + 48) := by grind
  rw [hpow]
  have hm : ((n + 48) * (n + 48) * (n + 48) * (n + 48) * (n + 48)) % 5 =
      (((n + 48) % 5) * ((n + 48) % 5) * ((n + 48) % 5) * ((n + 48) % 5) * ((n + 48) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 48) % 5 < 5 := Nat.mod_lt (n + 48) (by decide)
  match (n + 48) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
