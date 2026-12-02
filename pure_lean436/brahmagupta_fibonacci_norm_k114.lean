theorem brahmagupta_fibonacci_norm_k114 (a b c d : Int) :
    (a * a + 114 * (b * b)) * (c * c + 114 * (d * d)) =
    (a * c - 114 * (b * d)) * (a * c - 114 * (b * d)) + 114 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
