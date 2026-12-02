theorem brahmagupta_fibonacci_norm_k197 (a b c d : Int) :
    (a * a + 197 * (b * b)) * (c * c + 197 * (d * d)) =
    (a * c - 197 * (b * d)) * (a * c - 197 * (b * d)) + 197 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
