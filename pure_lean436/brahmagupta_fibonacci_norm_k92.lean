theorem brahmagupta_fibonacci_norm_k92 (a b c d : Int) :
    (a * a + 92 * (b * b)) * (c * c + 92 * (d * d)) =
    (a * c - 92 * (b * d)) * (a * c - 92 * (b * d)) + 92 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
