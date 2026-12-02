theorem brahmagupta_fibonacci_norm_k177 (a b c d : Int) :
    (a * a + 177 * (b * b)) * (c * c + 177 * (d * d)) =
    (a * c - 177 * (b * d)) * (a * c - 177 * (b * d)) + 177 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
