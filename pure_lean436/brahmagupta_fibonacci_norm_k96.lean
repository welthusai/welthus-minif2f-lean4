theorem brahmagupta_fibonacci_norm_k96 (a b c d : Int) :
    (a * a + 96 * (b * b)) * (c * c + 96 * (d * d)) =
    (a * c - 96 * (b * d)) * (a * c - 96 * (b * d)) + 96 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
