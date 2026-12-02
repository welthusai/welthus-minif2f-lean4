theorem brahmagupta_fibonacci_norm_k15 (a b c d : Int) :
    (a * a + 15 * (b * b)) * (c * c + 15 * (d * d)) =
    (a * c - 15 * (b * d)) * (a * c - 15 * (b * d)) + 15 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
