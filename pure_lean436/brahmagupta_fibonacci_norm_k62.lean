theorem brahmagupta_fibonacci_norm_k62 (a b c d : Int) :
    (a * a + 62 * (b * b)) * (c * c + 62 * (d * d)) =
    (a * c - 62 * (b * d)) * (a * c - 62 * (b * d)) + 62 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
