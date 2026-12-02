theorem brahmagupta_fibonacci_norm_k117 (a b c d : Int) :
    (a * a + 117 * (b * b)) * (c * c + 117 * (d * d)) =
    (a * c - 117 * (b * d)) * (a * c - 117 * (b * d)) + 117 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
