theorem welthus_synth_11_gcd_comm (a b : Nat) : Nat.gcd a b = Nat.gcd b a := by
  exact Nat.gcd_comm a b
