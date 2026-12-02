theorem brahmagupta_fibonacci_norm_k36 (a b c d : Int) :
    (a * a + 36 * (b * b)) * (c * c + 36 * (d * d)) =
    (a * c - 36 * (b * d)) * (a * c - 36 * (b * d)) + 36 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
