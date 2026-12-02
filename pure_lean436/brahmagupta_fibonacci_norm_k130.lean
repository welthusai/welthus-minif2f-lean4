theorem brahmagupta_fibonacci_norm_k130 (a b c d : Int) :
    (a * a + 130 * (b * b)) * (c * c + 130 * (d * d)) =
    (a * c - 130 * (b * d)) * (a * c - 130 * (b * d)) + 130 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
