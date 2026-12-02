theorem brahmagupta_fibonacci_norm_k186 (a b c d : Int) :
    (a * a + 186 * (b * b)) * (c * c + 186 * (d * d)) =
    (a * c - 186 * (b * d)) * (a * c - 186 * (b * d)) + 186 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
