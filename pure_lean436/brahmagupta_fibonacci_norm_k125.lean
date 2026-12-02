theorem brahmagupta_fibonacci_norm_k125 (a b c d : Int) :
    (a * a + 125 * (b * b)) * (c * c + 125 * (d * d)) =
    (a * c - 125 * (b * d)) * (a * c - 125 * (b * d)) + 125 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
