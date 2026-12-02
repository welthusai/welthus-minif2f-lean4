theorem brahmagupta_fibonacci_norm_k110 (a b c d : Int) :
    (a * a + 110 * (b * b)) * (c * c + 110 * (d * d)) =
    (a * c - 110 * (b * d)) * (a * c - 110 * (b * d)) + 110 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
