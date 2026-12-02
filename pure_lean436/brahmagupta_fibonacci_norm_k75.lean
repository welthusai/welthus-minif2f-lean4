theorem brahmagupta_fibonacci_norm_k75 (a b c d : Int) :
    (a * a + 75 * (b * b)) * (c * c + 75 * (d * d)) =
    (a * c - 75 * (b * d)) * (a * c - 75 * (b * d)) + 75 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
