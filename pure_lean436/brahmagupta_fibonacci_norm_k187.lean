theorem brahmagupta_fibonacci_norm_k187 (a b c d : Int) :
    (a * a + 187 * (b * b)) * (c * c + 187 * (d * d)) =
    (a * c - 187 * (b * d)) * (a * c - 187 * (b * d)) + 187 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
