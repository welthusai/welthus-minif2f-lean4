theorem brahmagupta_fibonacci_norm_k207 (a b c d : Int) :
    (a * a + 207 * (b * b)) * (c * c + 207 * (d * d)) =
    (a * c - 207 * (b * d)) * (a * c - 207 * (b * d)) + 207 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
