theorem welthus_synth_11_gcd_dvd_left (a b : Nat) : Nat.gcd a b ∣ a := by
  exact Nat.gcd_dvd_left a b
