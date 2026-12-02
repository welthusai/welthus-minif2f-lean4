theorem fermat_p5_linear_shift_c56 (n : Nat) : ((n + 56) ^ 5) % 5 = (n + 56) % 5 := by
  have hpow : (n + 56) ^ 5 = (n + 56) * (n + 56) * (n + 56) * (n + 56) * (n + 56) := by grind
  rw [hpow]
  have hm : ((n + 56) * (n + 56) * (n + 56) * (n + 56) * (n + 56)) % 5 =
      (((n + 56) % 5) * ((n + 56) % 5) * ((n + 56) % 5) * ((n + 56) % 5) * ((n + 56) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 56) % 5 < 5 := Nat.mod_lt (n + 56) (by decide)
  match (n + 56) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
