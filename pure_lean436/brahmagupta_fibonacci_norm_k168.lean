theorem brahmagupta_fibonacci_norm_k168 (a b c d : Int) :
    (a * a + 168 * (b * b)) * (c * c + 168 * (d * d)) =
    (a * c - 168 * (b * d)) * (a * c - 168 * (b * d)) + 168 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
