theorem brahmagupta_fibonacci_norm_k26 (a b c d : Int) :
    (a * a + 26 * (b * b)) * (c * c + 26 * (d * d)) =
    (a * c - 26 * (b * d)) * (a * c - 26 * (b * d)) + 26 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
