theorem brahmagupta_fibonacci_norm_k72 (a b c d : Int) :
    (a * a + 72 * (b * b)) * (c * c + 72 * (d * d)) =
    (a * c - 72 * (b * d)) * (a * c - 72 * (b * d)) + 72 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
