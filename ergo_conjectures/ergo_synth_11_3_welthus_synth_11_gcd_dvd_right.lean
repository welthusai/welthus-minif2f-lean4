theorem welthus_synth_11_gcd_dvd_right (a b : Nat) : Nat.gcd a b ∣ b := by
  exact Nat.gcd_dvd_right a b
