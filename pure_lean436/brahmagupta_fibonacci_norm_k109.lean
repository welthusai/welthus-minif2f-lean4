theorem brahmagupta_fibonacci_norm_k109 (a b c d : Int) :
    (a * a + 109 * (b * b)) * (c * c + 109 * (d * d)) =
    (a * c - 109 * (b * d)) * (a * c - 109 * (b * d)) + 109 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
