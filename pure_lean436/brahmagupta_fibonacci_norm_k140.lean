theorem brahmagupta_fibonacci_norm_k140 (a b c d : Int) :
    (a * a + 140 * (b * b)) * (c * c + 140 * (d * d)) =
    (a * c - 140 * (b * d)) * (a * c - 140 * (b * d)) + 140 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
