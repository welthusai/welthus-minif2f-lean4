theorem brahmagupta_fibonacci_norm_k199 (a b c d : Int) :
    (a * a + 199 * (b * b)) * (c * c + 199 * (d * d)) =
    (a * c - 199 * (b * d)) * (a * c - 199 * (b * d)) + 199 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
