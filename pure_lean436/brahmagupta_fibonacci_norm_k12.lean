theorem brahmagupta_fibonacci_norm_k12 (a b c d : Int) :
    (a * a + 12 * (b * b)) * (c * c + 12 * (d * d)) =
    (a * c - 12 * (b * d)) * (a * c - 12 * (b * d)) + 12 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
