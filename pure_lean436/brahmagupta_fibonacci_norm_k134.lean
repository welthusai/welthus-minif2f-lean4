theorem brahmagupta_fibonacci_norm_k134 (a b c d : Int) :
    (a * a + 134 * (b * b)) * (c * c + 134 * (d * d)) =
    (a * c - 134 * (b * d)) * (a * c - 134 * (b * d)) + 134 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
