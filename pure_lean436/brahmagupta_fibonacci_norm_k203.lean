theorem brahmagupta_fibonacci_norm_k203 (a b c d : Int) :
    (a * a + 203 * (b * b)) * (c * c + 203 * (d * d)) =
    (a * c - 203 * (b * d)) * (a * c - 203 * (b * d)) + 203 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
