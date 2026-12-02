theorem fermat_p5_linear_shift_c30 (n : Nat) : ((n + 30) ^ 5) % 5 = (n + 30) % 5 := by
  have hpow : (n + 30) ^ 5 = (n + 30) * (n + 30) * (n + 30) * (n + 30) * (n + 30) := by grind
  rw [hpow]
  have hm : ((n + 30) * (n + 30) * (n + 30) * (n + 30) * (n + 30)) % 5 =
      (((n + 30) % 5) * ((n + 30) % 5) * ((n + 30) % 5) * ((n + 30) % 5) * ((n + 30) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 30) % 5 < 5 := Nat.mod_lt (n + 30) (by decide)
  match (n + 30) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
