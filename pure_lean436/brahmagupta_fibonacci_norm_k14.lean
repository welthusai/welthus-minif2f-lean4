theorem brahmagupta_fibonacci_norm_k14 (a b c d : Int) :
    (a * a + 14 * (b * b)) * (c * c + 14 * (d * d)) =
    (a * c - 14 * (b * d)) * (a * c - 14 * (b * d)) + 14 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
