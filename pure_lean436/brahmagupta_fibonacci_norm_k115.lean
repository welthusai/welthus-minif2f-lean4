theorem brahmagupta_fibonacci_norm_k115 (a b c d : Int) :
    (a * a + 115 * (b * b)) * (c * c + 115 * (d * d)) =
    (a * c - 115 * (b * d)) * (a * c - 115 * (b * d)) + 115 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
