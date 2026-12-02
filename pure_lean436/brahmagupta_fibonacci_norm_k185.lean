theorem brahmagupta_fibonacci_norm_k185 (a b c d : Int) :
    (a * a + 185 * (b * b)) * (c * c + 185 * (d * d)) =
    (a * c - 185 * (b * d)) * (a * c - 185 * (b * d)) + 185 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
