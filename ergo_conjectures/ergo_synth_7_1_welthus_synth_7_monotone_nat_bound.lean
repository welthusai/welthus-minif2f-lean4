theorem welthus_synth_7_monotone_nat_bound (f : Nat → Nat)
    (hf : ∀ x y, x ≤ y → f x ≤ f y) (a b : Nat) (h : a ≤ b) :
    f a ≤ f b := by
  exact hf a b h
