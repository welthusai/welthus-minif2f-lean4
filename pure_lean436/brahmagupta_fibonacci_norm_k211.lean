theorem brahmagupta_fibonacci_norm_k211 (a b c d : Int) :
    (a * a + 211 * (b * b)) * (c * c + 211 * (d * d)) =
    (a * c - 211 * (b * d)) * (a * c - 211 * (b * d)) + 211 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
