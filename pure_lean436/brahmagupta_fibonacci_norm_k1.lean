theorem brahmagupta_fibonacci_norm_k1 (a b c d : Int) :
    (a * a + 1 * (b * b)) * (c * c + 1 * (d * d)) =
    (a * c - 1 * (b * d)) * (a * c - 1 * (b * d)) + 1 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
