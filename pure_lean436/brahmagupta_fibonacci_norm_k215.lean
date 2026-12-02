theorem brahmagupta_fibonacci_norm_k215 (a b c d : Int) :
    (a * a + 215 * (b * b)) * (c * c + 215 * (d * d)) =
    (a * c - 215 * (b * d)) * (a * c - 215 * (b * d)) + 215 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
