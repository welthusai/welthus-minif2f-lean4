theorem brahmagupta_fibonacci_norm_k150 (a b c d : Int) :
    (a * a + 150 * (b * b)) * (c * c + 150 * (d * d)) =
    (a * c - 150 * (b * d)) * (a * c - 150 * (b * d)) + 150 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
