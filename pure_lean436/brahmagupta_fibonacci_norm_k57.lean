theorem brahmagupta_fibonacci_norm_k57 (a b c d : Int) :
    (a * a + 57 * (b * b)) * (c * c + 57 * (d * d)) =
    (a * c - 57 * (b * d)) * (a * c - 57 * (b * d)) + 57 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
