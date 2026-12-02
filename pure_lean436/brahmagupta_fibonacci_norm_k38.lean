theorem brahmagupta_fibonacci_norm_k38 (a b c d : Int) :
    (a * a + 38 * (b * b)) * (c * c + 38 * (d * d)) =
    (a * c - 38 * (b * d)) * (a * c - 38 * (b * d)) + 38 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
