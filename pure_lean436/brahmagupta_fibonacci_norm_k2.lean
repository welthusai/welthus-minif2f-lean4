theorem brahmagupta_fibonacci_norm_k2 (a b c d : Int) :
    (a * a + 2 * (b * b)) * (c * c + 2 * (d * d)) =
    (a * c - 2 * (b * d)) * (a * c - 2 * (b * d)) + 2 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
