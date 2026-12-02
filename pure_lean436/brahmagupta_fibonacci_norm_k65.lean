theorem brahmagupta_fibonacci_norm_k65 (a b c d : Int) :
    (a * a + 65 * (b * b)) * (c * c + 65 * (d * d)) =
    (a * c - 65 * (b * d)) * (a * c - 65 * (b * d)) + 65 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
