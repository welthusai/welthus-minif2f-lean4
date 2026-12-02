theorem brahmagupta_fibonacci_norm_k68 (a b c d : Int) :
    (a * a + 68 * (b * b)) * (c * c + 68 * (d * d)) =
    (a * c - 68 * (b * d)) * (a * c - 68 * (b * d)) + 68 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
