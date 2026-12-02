theorem brahmagupta_fibonacci_norm_k198 (a b c d : Int) :
    (a * a + 198 * (b * b)) * (c * c + 198 * (d * d)) =
    (a * c - 198 * (b * d)) * (a * c - 198 * (b * d)) + 198 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
