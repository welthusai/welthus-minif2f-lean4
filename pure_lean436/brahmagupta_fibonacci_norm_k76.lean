theorem brahmagupta_fibonacci_norm_k76 (a b c d : Int) :
    (a * a + 76 * (b * b)) * (c * c + 76 * (d * d)) =
    (a * c - 76 * (b * d)) * (a * c - 76 * (b * d)) + 76 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
