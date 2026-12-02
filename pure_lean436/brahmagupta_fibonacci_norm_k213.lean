theorem brahmagupta_fibonacci_norm_k213 (a b c d : Int) :
    (a * a + 213 * (b * b)) * (c * c + 213 * (d * d)) =
    (a * c - 213 * (b * d)) * (a * c - 213 * (b * d)) + 213 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
