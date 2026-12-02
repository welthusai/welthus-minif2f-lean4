theorem brahmagupta_fibonacci_norm_k149 (a b c d : Int) :
    (a * a + 149 * (b * b)) * (c * c + 149 * (d * d)) =
    (a * c - 149 * (b * d)) * (a * c - 149 * (b * d)) + 149 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
