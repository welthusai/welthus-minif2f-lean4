theorem brahmagupta_fibonacci_norm_k4 (a b c d : Int) :
    (a * a + 4 * (b * b)) * (c * c + 4 * (d * d)) =
    (a * c - 4 * (b * d)) * (a * c - 4 * (b * d)) + 4 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
