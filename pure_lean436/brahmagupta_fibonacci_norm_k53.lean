theorem brahmagupta_fibonacci_norm_k53 (a b c d : Int) :
    (a * a + 53 * (b * b)) * (c * c + 53 * (d * d)) =
    (a * c - 53 * (b * d)) * (a * c - 53 * (b * d)) + 53 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
