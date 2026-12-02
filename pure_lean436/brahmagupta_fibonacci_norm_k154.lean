theorem brahmagupta_fibonacci_norm_k154 (a b c d : Int) :
    (a * a + 154 * (b * b)) * (c * c + 154 * (d * d)) =
    (a * c - 154 * (b * d)) * (a * c - 154 * (b * d)) + 154 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
