theorem brahmagupta_fibonacci_norm_k127 (a b c d : Int) :
    (a * a + 127 * (b * b)) * (c * c + 127 * (d * d)) =
    (a * c - 127 * (b * d)) * (a * c - 127 * (b * d)) + 127 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
