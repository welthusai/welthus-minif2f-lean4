theorem welthus_synth_7_monotone_int_bound (f : Int → Int)
    (hf : ∀ x y, x ≤ y → f x ≤ f y) (a b : Int) (h : a ≤ b) :
    f a ≤ f b := by
  exact hf a b h
