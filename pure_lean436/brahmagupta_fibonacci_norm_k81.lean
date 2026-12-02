theorem brahmagupta_fibonacci_norm_k81 (a b c d : Int) :
    (a * a + 81 * (b * b)) * (c * c + 81 * (d * d)) =
    (a * c - 81 * (b * d)) * (a * c - 81 * (b * d)) + 81 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
