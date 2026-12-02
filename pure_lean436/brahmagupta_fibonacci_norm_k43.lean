theorem brahmagupta_fibonacci_norm_k43 (a b c d : Int) :
    (a * a + 43 * (b * b)) * (c * c + 43 * (d * d)) =
    (a * c - 43 * (b * d)) * (a * c - 43 * (b * d)) + 43 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
