theorem brahmagupta_fibonacci_norm_k190 (a b c d : Int) :
    (a * a + 190 * (b * b)) * (c * c + 190 * (d * d)) =
    (a * c - 190 * (b * d)) * (a * c - 190 * (b * d)) + 190 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
