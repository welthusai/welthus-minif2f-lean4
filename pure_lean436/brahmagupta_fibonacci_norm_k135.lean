theorem brahmagupta_fibonacci_norm_k135 (a b c d : Int) :
    (a * a + 135 * (b * b)) * (c * c + 135 * (d * d)) =
    (a * c - 135 * (b * d)) * (a * c - 135 * (b * d)) + 135 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
