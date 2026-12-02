theorem brahmagupta_fibonacci_norm_k23 (a b c d : Int) :
    (a * a + 23 * (b * b)) * (c * c + 23 * (d * d)) =
    (a * c - 23 * (b * d)) * (a * c - 23 * (b * d)) + 23 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
