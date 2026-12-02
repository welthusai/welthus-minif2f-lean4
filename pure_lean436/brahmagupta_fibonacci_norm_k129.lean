theorem brahmagupta_fibonacci_norm_k129 (a b c d : Int) :
    (a * a + 129 * (b * b)) * (c * c + 129 * (d * d)) =
    (a * c - 129 * (b * d)) * (a * c - 129 * (b * d)) + 129 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
