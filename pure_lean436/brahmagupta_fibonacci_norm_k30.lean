theorem brahmagupta_fibonacci_norm_k30 (a b c d : Int) :
    (a * a + 30 * (b * b)) * (c * c + 30 * (d * d)) =
    (a * c - 30 * (b * d)) * (a * c - 30 * (b * d)) + 30 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
