theorem brahmagupta_fibonacci_norm_k164 (a b c d : Int) :
    (a * a + 164 * (b * b)) * (c * c + 164 * (d * d)) =
    (a * c - 164 * (b * d)) * (a * c - 164 * (b * d)) + 164 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
