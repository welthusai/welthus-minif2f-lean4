theorem brahmagupta_fibonacci_norm_k98 (a b c d : Int) :
    (a * a + 98 * (b * b)) * (c * c + 98 * (d * d)) =
    (a * c - 98 * (b * d)) * (a * c - 98 * (b * d)) + 98 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
