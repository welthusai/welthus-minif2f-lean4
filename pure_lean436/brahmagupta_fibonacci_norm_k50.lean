theorem brahmagupta_fibonacci_norm_k50 (a b c d : Int) :
    (a * a + 50 * (b * b)) * (c * c + 50 * (d * d)) =
    (a * c - 50 * (b * d)) * (a * c - 50 * (b * d)) + 50 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
