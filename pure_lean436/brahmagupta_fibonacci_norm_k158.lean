theorem brahmagupta_fibonacci_norm_k158 (a b c d : Int) :
    (a * a + 158 * (b * b)) * (c * c + 158 * (d * d)) =
    (a * c - 158 * (b * d)) * (a * c - 158 * (b * d)) + 158 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
