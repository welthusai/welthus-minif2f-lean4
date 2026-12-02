theorem brahmagupta_fibonacci_norm_k58 (a b c d : Int) :
    (a * a + 58 * (b * b)) * (c * c + 58 * (d * d)) =
    (a * c - 58 * (b * d)) * (a * c - 58 * (b * d)) + 58 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
