theorem brahmagupta_fibonacci_norm_k146 (a b c d : Int) :
    (a * a + 146 * (b * b)) * (c * c + 146 * (d * d)) =
    (a * c - 146 * (b * d)) * (a * c - 146 * (b * d)) + 146 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
