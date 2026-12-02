theorem brahmagupta_fibonacci_norm_k126 (a b c d : Int) :
    (a * a + 126 * (b * b)) * (c * c + 126 * (d * d)) =
    (a * c - 126 * (b * d)) * (a * c - 126 * (b * d)) + 126 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
