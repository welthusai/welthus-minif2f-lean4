theorem brahmagupta_fibonacci_norm_k6 (a b c d : Int) :
    (a * a + 6 * (b * b)) * (c * c + 6 * (d * d)) =
    (a * c - 6 * (b * d)) * (a * c - 6 * (b * d)) + 6 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
