theorem brahmagupta_fibonacci_norm_k124 (a b c d : Int) :
    (a * a + 124 * (b * b)) * (c * c + 124 * (d * d)) =
    (a * c - 124 * (b * d)) * (a * c - 124 * (b * d)) + 124 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
