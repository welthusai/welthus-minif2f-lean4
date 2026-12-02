theorem brahmagupta_fibonacci_norm_k5 (a b c d : Int) :
    (a * a + 5 * (b * b)) * (c * c + 5 * (d * d)) =
    (a * c - 5 * (b * d)) * (a * c - 5 * (b * d)) + 5 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
