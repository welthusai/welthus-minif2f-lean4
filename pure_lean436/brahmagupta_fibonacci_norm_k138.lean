theorem brahmagupta_fibonacci_norm_k138 (a b c d : Int) :
    (a * a + 138 * (b * b)) * (c * c + 138 * (d * d)) =
    (a * c - 138 * (b * d)) * (a * c - 138 * (b * d)) + 138 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
