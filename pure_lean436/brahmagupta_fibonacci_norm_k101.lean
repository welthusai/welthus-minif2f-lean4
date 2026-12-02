theorem brahmagupta_fibonacci_norm_k101 (a b c d : Int) :
    (a * a + 101 * (b * b)) * (c * c + 101 * (d * d)) =
    (a * c - 101 * (b * d)) * (a * c - 101 * (b * d)) + 101 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
