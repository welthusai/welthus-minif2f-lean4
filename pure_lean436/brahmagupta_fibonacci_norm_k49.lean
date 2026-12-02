theorem brahmagupta_fibonacci_norm_k49 (a b c d : Int) :
    (a * a + 49 * (b * b)) * (c * c + 49 * (d * d)) =
    (a * c - 49 * (b * d)) * (a * c - 49 * (b * d)) + 49 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
