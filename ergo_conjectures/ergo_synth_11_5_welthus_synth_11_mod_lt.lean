theorem welthus_synth_11_mod_lt (a b : Nat) (h : b > 0) : a % b < b := by
  exact Nat.mod_lt a h
