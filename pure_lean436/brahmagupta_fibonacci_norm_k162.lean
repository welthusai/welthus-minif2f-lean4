theorem brahmagupta_fibonacci_norm_k162 (a b c d : Int) :
    (a * a + 162 * (b * b)) * (c * c + 162 * (d * d)) =
    (a * c - 162 * (b * d)) * (a * c - 162 * (b * d)) + 162 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
