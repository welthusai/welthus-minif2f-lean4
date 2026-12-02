theorem brahmagupta_fibonacci_norm_k196 (a b c d : Int) :
    (a * a + 196 * (b * b)) * (c * c + 196 * (d * d)) =
    (a * c - 196 * (b * d)) * (a * c - 196 * (b * d)) + 196 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
