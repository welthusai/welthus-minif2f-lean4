theorem brahmagupta_fibonacci_norm_k22 (a b c d : Int) :
    (a * a + 22 * (b * b)) * (c * c + 22 * (d * d)) =
    (a * c - 22 * (b * d)) * (a * c - 22 * (b * d)) + 22 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
