theorem brahmagupta_fibonacci_norm_k176 (a b c d : Int) :
    (a * a + 176 * (b * b)) * (c * c + 176 * (d * d)) =
    (a * c - 176 * (b * d)) * (a * c - 176 * (b * d)) + 176 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
