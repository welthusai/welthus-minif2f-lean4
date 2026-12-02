theorem brahmagupta_fibonacci_norm_k90 (a b c d : Int) :
    (a * a + 90 * (b * b)) * (c * c + 90 * (d * d)) =
    (a * c - 90 * (b * d)) * (a * c - 90 * (b * d)) + 90 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
