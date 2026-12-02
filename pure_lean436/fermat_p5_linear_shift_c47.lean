theorem fermat_p5_linear_shift_c47 (n : Nat) : ((n + 47) ^ 5) % 5 = (n + 47) % 5 := by
  have hpow : (n + 47) ^ 5 = (n + 47) * (n + 47) * (n + 47) * (n + 47) * (n + 47) := by grind
  rw [hpow]
  have hm : ((n + 47) * (n + 47) * (n + 47) * (n + 47) * (n + 47)) % 5 =
      (((n + 47) % 5) * ((n + 47) % 5) * ((n + 47) % 5) * ((n + 47) % 5) * ((n + 47) % 5)) % 5 := by
    simp [Nat.mul_mod]
  rw [hm]
  have hlt : (n + 47) % 5 < 5 := Nat.mod_lt (n + 47) (by decide)
  match (n + 47) % 5, hlt with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
