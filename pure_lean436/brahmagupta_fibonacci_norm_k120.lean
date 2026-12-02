theorem brahmagupta_fibonacci_norm_k120 (a b c d : Int) :
    (a * a + 120 * (b * b)) * (c * c + 120 * (d * d)) =
    (a * c - 120 * (b * d)) * (a * c - 120 * (b * d)) + 120 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
