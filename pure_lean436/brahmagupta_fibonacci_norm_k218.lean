theorem brahmagupta_fibonacci_norm_k218 (a b c d : Int) :
    (a * a + 218 * (b * b)) * (c * c + 218 * (d * d)) =
    (a * c - 218 * (b * d)) * (a * c - 218 * (b * d)) + 218 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
