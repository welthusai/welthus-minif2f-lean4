theorem brahmagupta_fibonacci_norm_k179 (a b c d : Int) :
    (a * a + 179 * (b * b)) * (c * c + 179 * (d * d)) =
    (a * c - 179 * (b * d)) * (a * c - 179 * (b * d)) + 179 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
