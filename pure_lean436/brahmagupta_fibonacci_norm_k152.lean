theorem brahmagupta_fibonacci_norm_k152 (a b c d : Int) :
    (a * a + 152 * (b * b)) * (c * c + 152 * (d * d)) =
    (a * c - 152 * (b * d)) * (a * c - 152 * (b * d)) + 152 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
