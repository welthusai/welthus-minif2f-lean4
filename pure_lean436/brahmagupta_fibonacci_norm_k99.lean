theorem brahmagupta_fibonacci_norm_k99 (a b c d : Int) :
    (a * a + 99 * (b * b)) * (c * c + 99 * (d * d)) =
    (a * c - 99 * (b * d)) * (a * c - 99 * (b * d)) + 99 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
