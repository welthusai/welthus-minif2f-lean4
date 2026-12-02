theorem brahmagupta_fibonacci_norm_k116 (a b c d : Int) :
    (a * a + 116 * (b * b)) * (c * c + 116 * (d * d)) =
    (a * c - 116 * (b * d)) * (a * c - 116 * (b * d)) + 116 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
