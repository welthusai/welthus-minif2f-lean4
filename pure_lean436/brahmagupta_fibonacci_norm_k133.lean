theorem brahmagupta_fibonacci_norm_k133 (a b c d : Int) :
    (a * a + 133 * (b * b)) * (c * c + 133 * (d * d)) =
    (a * c - 133 * (b * d)) * (a * c - 133 * (b * d)) + 133 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
