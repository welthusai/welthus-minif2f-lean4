theorem brahmagupta_fibonacci_norm_k95 (a b c d : Int) :
    (a * a + 95 * (b * b)) * (c * c + 95 * (d * d)) =
    (a * c - 95 * (b * d)) * (a * c - 95 * (b * d)) + 95 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
