theorem brahmagupta_fibonacci_norm_k123 (a b c d : Int) :
    (a * a + 123 * (b * b)) * (c * c + 123 * (d * d)) =
    (a * c - 123 * (b * d)) * (a * c - 123 * (b * d)) + 123 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
