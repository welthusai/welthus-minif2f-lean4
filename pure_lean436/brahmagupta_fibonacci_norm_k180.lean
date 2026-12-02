theorem brahmagupta_fibonacci_norm_k180 (a b c d : Int) :
    (a * a + 180 * (b * b)) * (c * c + 180 * (d * d)) =
    (a * c - 180 * (b * d)) * (a * c - 180 * (b * d)) + 180 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
