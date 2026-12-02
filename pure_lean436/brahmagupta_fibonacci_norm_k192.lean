theorem brahmagupta_fibonacci_norm_k192 (a b c d : Int) :
    (a * a + 192 * (b * b)) * (c * c + 192 * (d * d)) =
    (a * c - 192 * (b * d)) * (a * c - 192 * (b * d)) + 192 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
