theorem brahmagupta_fibonacci_norm_k70 (a b c d : Int) :
    (a * a + 70 * (b * b)) * (c * c + 70 * (d * d)) =
    (a * c - 70 * (b * d)) * (a * c - 70 * (b * d)) + 70 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
