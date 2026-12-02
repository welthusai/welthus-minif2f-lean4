theorem brahmagupta_fibonacci_norm_k206 (a b c d : Int) :
    (a * a + 206 * (b * b)) * (c * c + 206 * (d * d)) =
    (a * c - 206 * (b * d)) * (a * c - 206 * (b * d)) + 206 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
