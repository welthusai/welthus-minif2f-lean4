theorem brahmagupta_fibonacci_norm_k28 (a b c d : Int) :
    (a * a + 28 * (b * b)) * (c * c + 28 * (d * d)) =
    (a * c - 28 * (b * d)) * (a * c - 28 * (b * d)) + 28 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
