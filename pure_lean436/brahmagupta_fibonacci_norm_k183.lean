theorem brahmagupta_fibonacci_norm_k183 (a b c d : Int) :
    (a * a + 183 * (b * b)) * (c * c + 183 * (d * d)) =
    (a * c - 183 * (b * d)) * (a * c - 183 * (b * d)) + 183 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
