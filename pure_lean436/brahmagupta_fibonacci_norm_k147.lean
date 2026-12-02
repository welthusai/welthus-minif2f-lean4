theorem brahmagupta_fibonacci_norm_k147 (a b c d : Int) :
    (a * a + 147 * (b * b)) * (c * c + 147 * (d * d)) =
    (a * c - 147 * (b * d)) * (a * c - 147 * (b * d)) + 147 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
