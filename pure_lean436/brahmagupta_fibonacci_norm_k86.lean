theorem brahmagupta_fibonacci_norm_k86 (a b c d : Int) :
    (a * a + 86 * (b * b)) * (c * c + 86 * (d * d)) =
    (a * c - 86 * (b * d)) * (a * c - 86 * (b * d)) + 86 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
