theorem brahmagupta_fibonacci_norm_k159 (a b c d : Int) :
    (a * a + 159 * (b * b)) * (c * c + 159 * (d * d)) =
    (a * c - 159 * (b * d)) * (a * c - 159 * (b * d)) + 159 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
