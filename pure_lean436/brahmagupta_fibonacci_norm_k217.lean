theorem brahmagupta_fibonacci_norm_k217 (a b c d : Int) :
    (a * a + 217 * (b * b)) * (c * c + 217 * (d * d)) =
    (a * c - 217 * (b * d)) * (a * c - 217 * (b * d)) + 217 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
