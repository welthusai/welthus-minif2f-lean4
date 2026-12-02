theorem brahmagupta_fibonacci_norm_k67 (a b c d : Int) :
    (a * a + 67 * (b * b)) * (c * c + 67 * (d * d)) =
    (a * c - 67 * (b * d)) * (a * c - 67 * (b * d)) + 67 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
