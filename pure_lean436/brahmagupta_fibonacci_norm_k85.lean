theorem brahmagupta_fibonacci_norm_k85 (a b c d : Int) :
    (a * a + 85 * (b * b)) * (c * c + 85 * (d * d)) =
    (a * c - 85 * (b * d)) * (a * c - 85 * (b * d)) + 85 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
