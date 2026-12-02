theorem brahmagupta_fibonacci_norm_k194 (a b c d : Int) :
    (a * a + 194 * (b * b)) * (c * c + 194 * (d * d)) =
    (a * c - 194 * (b * d)) * (a * c - 194 * (b * d)) + 194 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
