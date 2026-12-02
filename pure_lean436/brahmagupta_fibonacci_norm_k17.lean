theorem brahmagupta_fibonacci_norm_k17 (a b c d : Int) :
    (a * a + 17 * (b * b)) * (c * c + 17 * (d * d)) =
    (a * c - 17 * (b * d)) * (a * c - 17 * (b * d)) + 17 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
