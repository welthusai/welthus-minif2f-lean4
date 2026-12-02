theorem brahmagupta_fibonacci_norm_k107 (a b c d : Int) :
    (a * a + 107 * (b * b)) * (c * c + 107 * (d * d)) =
    (a * c - 107 * (b * d)) * (a * c - 107 * (b * d)) + 107 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
