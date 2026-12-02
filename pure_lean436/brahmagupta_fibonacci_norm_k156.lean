theorem brahmagupta_fibonacci_norm_k156 (a b c d : Int) :
    (a * a + 156 * (b * b)) * (c * c + 156 * (d * d)) =
    (a * c - 156 * (b * d)) * (a * c - 156 * (b * d)) + 156 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
