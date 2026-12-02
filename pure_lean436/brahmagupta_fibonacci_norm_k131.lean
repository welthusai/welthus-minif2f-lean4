theorem brahmagupta_fibonacci_norm_k131 (a b c d : Int) :
    (a * a + 131 * (b * b)) * (c * c + 131 * (d * d)) =
    (a * c - 131 * (b * d)) * (a * c - 131 * (b * d)) + 131 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
