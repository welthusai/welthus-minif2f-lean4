theorem welthus_synth_3_gcd_dvd_left (a b : Nat) : Nat.gcd a b ∣ a := by
  exact Nat.gcd_dvd_left a b
