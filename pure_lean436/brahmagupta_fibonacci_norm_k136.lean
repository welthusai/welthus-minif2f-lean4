theorem brahmagupta_fibonacci_norm_k136 (a b c d : Int) :
    (a * a + 136 * (b * b)) * (c * c + 136 * (d * d)) =
    (a * c - 136 * (b * d)) * (a * c - 136 * (b * d)) + 136 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
