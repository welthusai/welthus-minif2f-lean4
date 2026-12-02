theorem brahmagupta_fibonacci_norm_k39 (a b c d : Int) :
    (a * a + 39 * (b * b)) * (c * c + 39 * (d * d)) =
    (a * c - 39 * (b * d)) * (a * c - 39 * (b * d)) + 39 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
