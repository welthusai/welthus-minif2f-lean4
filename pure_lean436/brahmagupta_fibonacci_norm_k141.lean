theorem brahmagupta_fibonacci_norm_k141 (a b c d : Int) :
    (a * a + 141 * (b * b)) * (c * c + 141 * (d * d)) =
    (a * c - 141 * (b * d)) * (a * c - 141 * (b * d)) + 141 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
