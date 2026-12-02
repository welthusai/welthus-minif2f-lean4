theorem brahmagupta_fibonacci_norm_k105 (a b c d : Int) :
    (a * a + 105 * (b * b)) * (c * c + 105 * (d * d)) =
    (a * c - 105 * (b * d)) * (a * c - 105 * (b * d)) + 105 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
