theorem welthus_synth_7_nat_monotone_compose (f g : Nat → Nat)
    (hf : ∀ x y, x ≤ y → f x ≤ f y)
    (hg : ∀ x y, x ≤ y → g x ≤ g y)
    (a b : Nat) (h : a ≤ b) :
    f (g a) ≤ f (g b) := by
  apply hf
  apply hg
  exact h
