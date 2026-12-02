theorem brahmagupta_fibonacci_norm_k94 (a b c d : Int) :
    (a * a + 94 * (b * b)) * (c * c + 94 * (d * d)) =
    (a * c - 94 * (b * d)) * (a * c - 94 * (b * d)) + 94 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
