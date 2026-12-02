theorem brahmagupta_fibonacci_norm_k165 (a b c d : Int) :
    (a * a + 165 * (b * b)) * (c * c + 165 * (d * d)) =
    (a * c - 165 * (b * d)) * (a * c - 165 * (b * d)) + 165 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
