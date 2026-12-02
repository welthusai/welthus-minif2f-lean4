theorem brahmagupta_fibonacci_norm_k74 (a b c d : Int) :
    (a * a + 74 * (b * b)) * (c * c + 74 * (d * d)) =
    (a * c - 74 * (b * d)) * (a * c - 74 * (b * d)) + 74 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
